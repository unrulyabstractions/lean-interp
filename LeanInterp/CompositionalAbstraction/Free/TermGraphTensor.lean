import LeanInterp.CompositionalAbstraction.Free.TermGraphComp

/-!
# Tensor, copying and discarding for term graphs (Section 2, cd-categories)

A cd-category is a symmetric monoidal category in which every object can be copied and
discarded (Definition 1). For term graphs these structures are simple.

* The **tensor** `D ⊗ D'` places two term graphs side by side. Its boundaries are the disjoint
  unions of the boundaries, and its nodes are the nodes of both.
* A **wiring** is a term graph with no nodes: each output reads some input. Identities, swaps,
  copying and discarding are wirings. Copying reads one input twice; discarding reads nothing.

**Plain intuition.** Two circuits next to each other form one circuit. A circuit with no boxes
only reroutes wires: it may cross them, split one wire into two, or cut a wire off.

We build these term graphs on general boundaries and prove: their meanings in `Type` are the
expected functions (`interp_tensor_inl`, `interp_tensor_inr`, `interp_wiring`, `interp_copy`,
`interp_discard`, `interp_swap`); the tensor respects isomorphism (`Iso.tensor`); wirings compose
by composing their reindexings (`wiringCompIso`); and the tensor commutes with composition, the
interchange law (`interchangeIso`).

We do not assemble these into a Mathlib `MonoidalCategory` or `CopyDiscardCategory` instance on
`FreeCD`. Its objects are lists, so its tensor would be concatenation, and its structure maps
would be wirings reindexed along `Fin (m + n) ≃ Fin m ⊕ Fin n`; this reindexing and the
coherence proofs are not done.

## Main declarations

* `TermGraph.tensor`, `TermGraph.Iso.tensor`, `TermGraph.interchangeIso`.
* `TermGraph.wiring`, `TermGraph.copy`, `TermGraph.discard`, `TermGraph.swap`,
  `TermGraph.wiringCompIso`.
-/

namespace CompositionalAbstraction.Free

universe u v a a' b b' c c'

open BoxSignature

namespace TermGraph

variable {Γ : BoxSignature.{u}} {ι : Type a} {ι' : Type a'} {κ : Type b} {κ' : Type b'}
  {μ : Type c} {μ' : Type c'}

/-! ## Wirings -/

section Wiring

variable {inp : ι → Γ.Wire} {outp : κ → Γ.Wire}

/-- A **wiring**: a term graph with no nodes, whose output `k` reads the input `φ k`. The input
read must carry the label of the output. -/
def wiring (φ : κ → ι) (h : ∀ k, inp (φ k) = outp k) : TermGraph Γ inp outp where
  Node _ := PEmpty
  finite := Finite.of_injective (β := PEmpty.{u + 1}) (fun q ↦ q.2.elim) fun q ↦ q.2.elim
  arg _ n := n.elim
  arg_label _ n := n.elim
  out k := .inl (φ k)
  out_label := h
  acyclic := ⟨fun q ↦ q.2.elim⟩

/-- **Copying**: each wire of the boundary is read twice, once for each copy. -/
def copy (inp : ι → Γ.Wire) : TermGraph Γ inp (Sum.elim inp inp) :=
  wiring (Sum.elim _root_.id _root_.id) fun k ↦ by rcases k with i | i <;> rfl

/-- **Discarding**: no output, so every input is cut off. -/
def discard (inp : ι → Γ.Wire) : TermGraph Γ inp (PEmpty.elim : PEmpty.{1} → Γ.Wire) :=
  wiring PEmpty.elim fun k ↦ k.elim

/-- **Swapping** two boundaries placed side by side. -/
def swap (inp : ι → Γ.Wire) (inp' : ι' → Γ.Wire) :
    TermGraph Γ (Sum.elim inp inp') (Sum.elim inp' inp) :=
  wiring Sum.swap fun k ↦ by rcases k with i | i <;> rfl

variable (M : Γ.TypeModel.{u, v})

/-- A wiring means reading each output off the input it names. -/
theorem interp_wiring (φ : κ → ι) (h : ∀ k, inp (φ k) = outp k) (x : ∀ i, M.Val (inp i))
    (k : κ) : (wiring φ h).interp M x k = M.transport (h k) (x (φ k)) := rfl

/-- The first copy of copying is the input. -/
theorem interp_copy_inl (x : ∀ i, M.Val (inp i)) (i : ι) :
    (copy inp).interp M x (.inl i) = x i := rfl

/-- The second copy of copying is the input. -/
theorem interp_copy_inr (x : ∀ i, M.Val (inp i)) (i : ι) :
    (copy inp).interp M x (.inr i) = x i := rfl

/-- Discarding has no outputs, so its meaning is the unique function to the empty product. -/
theorem interp_discard (x : ∀ i, M.Val (inp i)) (y : ∀ k : PEmpty.{1}, M.Val k.elim) :
    (discard inp).interp M x = y :=
  funext fun k ↦ k.elim

/-- Swapping sends the left input to the right output. -/
theorem interp_swap_inr {inp' : ι' → Γ.Wire} (x : ∀ i, M.Val (Sum.elim inp inp' i)) (i : ι) :
    (swap inp inp').interp M x (.inr i) = x (.inl i) := rfl

/-- Swapping sends the right input to the left output. -/
theorem interp_swap_inl {inp' : ι' → Γ.Wire} (x : ∀ i, M.Val (Sum.elim inp inp' i)) (i : ι') :
    (swap inp inp').interp M x (.inl i) = x (.inr i) := rfl

/-- **Wirings compose by composing their reindexings**: following `φ` and then `ψ` is the
wiring that reads `φ (ψ k)`. With identities, swaps, copying and discarding all wirings, this
gives every equation between such structural term graphs. -/
def wiringCompIso {mid : κ → Γ.Wire} {outp' : μ → Γ.Wire} (φ : κ → ι)
    (h : ∀ k, inp (φ k) = mid k) (ψ : μ → κ) (h' : ∀ m, mid (ψ m) = outp' m) :
    Iso ((wiring φ h).comp (wiring ψ h')) (wiring (φ ∘ ψ) fun m ↦ (h (ψ m)).trans (h' m)) where
  equiv _ := Equiv.emptySum PEmpty PEmpty
  arg_equiv _ n := by rcases n with n | n <;> exact n.elim
  out_equiv _ := rfl

end Wiring

/-! ## The tensor -/

section Tensor

variable {inp : ι → Γ.Wire} {inp' : ι' → Γ.Wire} {outp : κ → Γ.Wire} {outp' : κ' → Γ.Wire}
  (D : TermGraph Γ inp outp) (D' : TermGraph Γ inp' outp')

/-- The nodes of a tensor: the copies of each box in the left graph, then in the right graph. -/
abbrev TensorNode (f : Γ.Box) : Type u := D.Node f ⊕ D'.Node f

/-- A source of the left graph, read in the tensor. -/
def tensorLeft (s : Γ.Source ι D.Node) : Γ.Source (ι ⊕ ι') (TensorNode D D') :=
  Source.map Sum.inl (fun _ ↦ Sum.inl) s

/-- A source of the right graph, read in the tensor. -/
def tensorRight (s : Γ.Source ι' D'.Node) : Γ.Source (ι ⊕ ι') (TensorNode D D') :=
  Source.map Sum.inr (fun _ ↦ Sum.inr) s

/-- A source of the left graph never names a node of the right graph. -/
theorem tensorLeft_ne_inr (s : Γ.Source ι D.Node) (g : Γ.Box) (m : D'.Node g) (p : Γ.Out g) :
    tensorLeft D D' s ≠ .inr ⟨g, .inr m, p⟩ := by
  rcases s with i | ⟨g', n', p'⟩ <;> intro h <;> cases h

/-- A source of the right graph never names a node of the left graph. -/
theorem tensorRight_ne_inr (s : Γ.Source ι' D'.Node) (g : Γ.Box) (m : D.Node g) (p : Γ.Out g) :
    tensorRight D D' s ≠ .inr ⟨g, .inl m, p⟩ := by
  rcases s with i | ⟨g', n', p'⟩ <;> intro h <;> cases h

/-- The sources of the nodes of a tensor. -/
def tensorArg (f : Γ.Box) :
    TensorNode D D' f → Γ.In f → Γ.Source (ι ⊕ ι') (TensorNode D D')
  | .inl n, j => tensorLeft D D' (D.arg f n j)
  | .inr n, j => tensorRight D D' (D'.arg f n j)

/-- The sources of the outputs of a tensor. -/
def tensorOut : κ ⊕ κ' → Γ.Source (ι ⊕ ι') (TensorNode D D')
  | .inl k => tensorLeft D D' (D.out k)
  | .inr k => tensorRight D D' (D'.out k)

/-- **The tensor of two term graphs**: place them side by side. The inputs and outputs are the
disjoint unions of those of the two graphs, and no wire crosses from one graph to the other. -/
def tensor : TermGraph Γ (Sum.elim inp inp') (Sum.elim outp outp') where
  Node := TensorNode D D'
  finite := Finite.of_injective _ sumSide_injective
  arg := tensorArg D D'
  arg_label f n j := by
    rcases n with n | n
    · exact (Source.label_map _ _ _ _).trans (D.arg_label f n j)
    · exact (Source.label_map _ _ _ _).trans (D'.arg_label f n j)
  out := tensorOut D D'
  out_label k := by
    rcases k with k | k
    · exact (Source.label_map _ _ _ _).trans (D.out_label k)
    · exact (Source.label_map _ _ _ _).trans (D'.out_label k)
  acyclic := by
    refine Subrelation.wf (r := InvImage (Sum.Lex D.Feeds D'.Feeds) sumSide) ?_
      (InvImage.wf _ (Sum.lex_wf D.feeds_wf D'.feeds_wf))
    rintro ⟨g, m | m⟩ ⟨f, n | n⟩ ⟨j, p, h⟩
    · exact Sum.Lex.inl ⟨j, p, (Source.map_eq_inr_iff fun _ _ h ↦ Sum.inl.inj h).1 h⟩
    · exact absurd h (tensorRight_ne_inr D D' _ g m p)
    · exact absurd h (tensorLeft_ne_inr D D' _ g m p)
    · exact Sum.Lex.inr ⟨j, p, (Source.map_eq_inr_iff fun _ _ h ↦ Sum.inr.inj h).1 h⟩

/-! ## The meaning of a tensor -/

variable (M : Γ.TypeModel.{u, v}) (x : ∀ i, M.Val (Sum.elim inp inp' i))

/-- A node of the left graph computes, in the tensor, its value at the left inputs. -/
theorem nodeVal_tensor_inl (n : D.Nodes) :
    (D.tensor D').nodeVal M x ⟨n.1, .inl n.2⟩ = D.nodeVal M (fun i ↦ x (.inl i)) n := by
  induction n using D.feeds_wf.induction with
  | h n ih =>
    refine (TermGraph.nodeVal_eq (D.tensor D') M x _).trans
      (Eq.trans ?_ (TermGraph.nodeVal_eq D M (fun i ↦ x (.inl i)) n).symm)
    congr 1
    funext j
    refine (argVal_eq (D.tensor D') M x _ _).trans
      (Eq.trans ?_ (argVal_eq D M (fun i ↦ x (.inl i)) n j).symm)
    apply M.transport_eq_of_heq
    change HEq ((D.tensor D').sourceVal M x (tensorLeft D D' (D.arg n.1 n.2 j))) _
    rcases h : D.arg n.1 n.2 j with i | ⟨g, m, p⟩
    · rfl
    · exact heq_of_eq (congrFun (ih ⟨g, m⟩ ⟨j, p, h⟩) p)

/-- A node of the right graph computes, in the tensor, its value at the right inputs. -/
theorem nodeVal_tensor_inr (n : D'.Nodes) :
    (D.tensor D').nodeVal M x ⟨n.1, .inr n.2⟩ = D'.nodeVal M (fun i ↦ x (.inr i)) n := by
  induction n using D'.feeds_wf.induction with
  | h n ih =>
    refine (TermGraph.nodeVal_eq (D.tensor D') M x _).trans
      (Eq.trans ?_ (TermGraph.nodeVal_eq D' M (fun i ↦ x (.inr i)) n).symm)
    congr 1
    funext j
    refine (argVal_eq (D.tensor D') M x _ _).trans
      (Eq.trans ?_ (argVal_eq D' M (fun i ↦ x (.inr i)) n j).symm)
    apply M.transport_eq_of_heq
    change HEq ((D.tensor D').sourceVal M x (tensorRight D D' (D'.arg n.1 n.2 j))) _
    rcases h : D'.arg n.1 n.2 j with i | ⟨g, m, p⟩
    · rfl
    · exact heq_of_eq (congrFun (ih ⟨g, m⟩ ⟨j, p, h⟩) p)

/-- **The left outputs of a tensor** are the outputs of the left graph at the left inputs. -/
theorem interp_tensor_inl (k : κ) :
    (D.tensor D').interp M x (.inl k) = D.interp M (fun i ↦ x (.inl i)) k := by
  apply M.transport_eq_of_heq
  change HEq ((D.tensor D').sourceVal M x (tensorLeft D D' (D.out k))) _
  rcases D.out k with i | ⟨g, m, p⟩
  · rfl
  · exact heq_of_eq (congrFun (nodeVal_tensor_inl D D' M x ⟨g, m⟩) p)

/-- **The right outputs of a tensor** are the outputs of the right graph at the right inputs. -/
theorem interp_tensor_inr (k : κ') :
    (D.tensor D').interp M x (.inr k) = D'.interp M (fun i ↦ x (.inr i)) k := by
  apply M.transport_eq_of_heq
  change HEq ((D.tensor D').sourceVal M x (tensorRight D D' (D'.out k))) _
  rcases D'.out k with i | ⟨g, m, p⟩
  · rfl
  · exact heq_of_eq (congrFun (nodeVal_tensor_inr D D' M x ⟨g, m⟩) p)

end Tensor

/-! ## The tensor in the free cd-category -/

section TensorIso

variable {inp : ι → Γ.Wire} {inp' : ι' → Γ.Wire} {outp : κ → Γ.Wire} {outp' : κ' → Γ.Wire}
  {D E : TermGraph Γ inp outp} {D' E' : TermGraph Γ inp' outp'}

/-- **The tensor respects isomorphism**, so it is well defined in the free cd-category. -/
def Iso.tensor (i : Iso D E) (i' : Iso D' E') : Iso (D.tensor D') (E.tensor E') where
  equiv f := Equiv.sumCongr (i.equiv f) (i'.equiv f)
  arg_equiv f n j := by
    rcases n with n | n
    · change tensorLeft E E' (E.arg f (i.equiv f n) j) =
        Source.map _root_.id _ (tensorLeft D D' (D.arg f n j))
      rw [i.arg_equiv]
      rcases D.arg f n j with i₀ | ⟨g, m, p⟩ <;> rfl
    · change tensorRight E E' (E'.arg f (i'.equiv f n) j) =
        Source.map _root_.id _ (tensorRight D D' (D'.arg f n j))
      rw [i'.arg_equiv]
      rcases D'.arg f n j with i₀ | ⟨g, m, p⟩ <;> rfl
  out_equiv k := by
    rcases k with k | k
    · change tensorLeft E E' (E.out k) = Source.map _root_.id _ (tensorLeft D D' (D.out k))
      rw [i.out_equiv]
      rcases D.out k with i₀ | ⟨g, m, p⟩ <;> rfl
    · change tensorRight E E' (E'.out k) = Source.map _root_.id _ (tensorRight D D' (D'.out k))
      rw [i'.out_equiv]
      rcases D'.out k with i₀ | ⟨g, m, p⟩ <;> rfl

end TensorIso

section Interchange

variable {inp : ι → Γ.Wire} {inp' : ι' → Γ.Wire} {mid : κ → Γ.Wire} {mid' : κ' → Γ.Wire}
  {outp : μ → Γ.Wire} {outp' : μ' → Γ.Wire}
  (D : TermGraph Γ inp mid) (E : TermGraph Γ mid outp)
  (D' : TermGraph Γ inp' mid') (E' : TermGraph Γ mid' outp')

/-- Regrouping the nodes of `(D ≫ E) ⊗ (D' ≫ E')` as those of `(D ⊗ D') ≫ (E ⊗ E')`. -/
abbrev interchangeEquiv (f : Γ.Box) :
    (D.comp E).Node f ⊕ (D'.comp E').Node f ≃ ((D.tensor D').comp (E.tensor E')).Node f :=
  Equiv.sumSumSumComm _ _ _ _

/-- A source of `D` reads the same on both sides of the interchange law. -/
theorem interchange_left (s : Γ.Source ι D.Node) :
    liftLeft (D.tensor D') (E.tensor E') (tensorLeft D D' s) =
      Source.map _root_.id (fun g ↦ interchangeEquiv D E D' E' g)
        (tensorLeft (D.comp E) (D'.comp E') (liftLeft D E s)) := by
  rcases s with i | ⟨g, m, p⟩ <;> rfl

/-- A source of `D'` reads the same on both sides of the interchange law. -/
theorem interchange_left' (s : Γ.Source ι' D'.Node) :
    liftLeft (D.tensor D') (E.tensor E') (tensorRight D D' s) =
      Source.map _root_.id (fun g ↦ interchangeEquiv D E D' E' g)
        (tensorRight (D.comp E) (D'.comp E') (liftLeft D' E' s)) := by
  rcases s with i | ⟨g, m, p⟩ <;> rfl

/-- A source of `E` reads the same on both sides of the interchange law. -/
theorem interchange_right (s : Γ.Source κ E.Node) :
    glue (D.tensor D') (E.tensor E') (tensorLeft E E' s) =
      Source.map _root_.id (fun g ↦ interchangeEquiv D E D' E' g)
        (tensorLeft (D.comp E) (D'.comp E') (glue D E s)) := by
  rcases s with k | ⟨g, m, p⟩
  · exact interchange_left D E D' E' (D.out k)
  · rfl

/-- A source of `E'` reads the same on both sides of the interchange law. -/
theorem interchange_right' (s : Γ.Source κ' E'.Node) :
    glue (D.tensor D') (E.tensor E') (tensorRight E E' s) =
      Source.map _root_.id (fun g ↦ interchangeEquiv D E D' E' g)
        (tensorRight (D.comp E) (D'.comp E') (glue D' E' s)) := by
  rcases s with k | ⟨g, m, p⟩
  · exact interchange_left' D E D' E' (D'.out k)
  · rfl

/-- **The interchange law**, up to isomorphism: `(D ≫ E) ⊗ (D' ≫ E')` is isomorphic to
`(D ⊗ D') ≫ (E ⊗ E')`. Both have the nodes of the four graphs, grouped differently. -/
def interchangeIso :
    Iso ((D.comp E).tensor (D'.comp E')) ((D.tensor D').comp (E.tensor E')) where
  equiv := interchangeEquiv D E D' E'
  arg_equiv f n j := by
    rcases n with (n | n) | (n | n)
    · exact interchange_left D E D' E' (D.arg f n j)
    · exact interchange_right D E D' E' (E.arg f n j)
    · exact interchange_left' D E D' E' (D'.arg f n j)
    · exact interchange_right' D E D' E' (E'.arg f n j)
  out_equiv k := by
    rcases k with k | k
    · exact interchange_right D E D' E' (E.out k)
    · exact interchange_right' D E D' E' (E'.out k)

end Interchange

end TermGraph

end CompositionalAbstraction.Free
