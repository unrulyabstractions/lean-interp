import LeanInterp.CompositionalAbstraction.Free.TermGraphInterp

/-!
# Composing term graphs (Section 2, composition of string diagrams)

Two string diagrams compose by plugging the outputs of the first into the inputs of the second.
For term graphs this is **gluing**: put the nodes of both side by side, and wherever the second
graph reads one of its inputs, read instead the source that feeds the matching output of the
first graph. The identity is the term graph with no nodes whose outputs read its inputs.

**Plain intuition.** Two circuits in a row form one circuit. A wire that ran from an input of the
second circuit now runs from wherever the first circuit got that value.

Composition is associative and unital up to isomorphism of term graphs, and it is compatible with
isomorphism. So it is well defined on morphisms of the free cd-category, which
`Free/TermGraphCategory.lean` uses to build the category. Composition also matches the
composition of functions: the meaning of a composite is the composite of the meanings
(`TermGraph.interp_comp`).

## Main declarations

* `TermGraph.comp`, `TermGraph.id`: composition and identities.
* `TermGraph.Iso.comp`: composition respects isomorphism.
* `TermGraph.idCompIso`, `TermGraph.compIdIso`, `TermGraph.assocIso`: the unit and associativity
  laws, up to isomorphism.
* `TermGraph.interp_id`, `TermGraph.interp_comp`: the meaning in `Type` is functorial.
-/

namespace CompositionalAbstraction.Free

universe u v a b c d

open BoxSignature

namespace TermGraph

variable {Γ : BoxSignature.{u}} {ι : Type a} {κ : Type b} {μ : Type c} {ν : Type d}
  {inp : ι → Γ.Wire} {mid : κ → Γ.Wire} {outp : μ → Γ.Wire} {last : ν → Γ.Wire}

/-! ## Identities -/

/-- **The identity term graph** on a boundary: no nodes, and each output reads the matching
input. It is the identity wire on every label of the boundary. -/
def id (inp : ι → Γ.Wire) : TermGraph Γ inp inp where
  Node _ := PEmpty
  finite := Finite.of_injective (β := PEmpty.{u + 1}) (fun q ↦ q.2.elim) fun q ↦ q.2.elim
  arg _ n := n.elim
  arg_label _ n := n.elim
  out k := .inl k
  out_label _ := rfl
  acyclic := ⟨fun q ↦ q.2.elim⟩

/-! ## Composition -/

variable (D : TermGraph Γ inp mid) (E : TermGraph Γ mid outp)

/-- The nodes of a composite: the copies of each box in the first graph, then in the second. -/
abbrev CompNode (f : Γ.Box) : Type u := D.Node f ⊕ E.Node f

/-- A source of the first graph, read in the composite. -/
def liftLeft (s : Γ.Source ι D.Node) : Γ.Source ι (CompNode D E) :=
  Source.map _root_.id (fun _ ↦ Sum.inl) s

/-- A source of the second graph, read in the composite. An input `k` of the second graph
becomes the source that feeds the output `k` of the first graph. -/
def glue (s : Γ.Source κ E.Node) : Γ.Source ι (CompNode D E) :=
  Source.subst (fun k ↦ liftLeft D E (D.out k)) (fun _ ↦ Sum.inr) s

@[simp] theorem glue_inl (k : κ) : glue D E (.inl k) = liftLeft D E (D.out k) := rfl

/-- A source of the first graph, read in the composite, keeps its label. -/
theorem label_liftLeft (s : Γ.Source ι D.Node) :
    Source.label inp (liftLeft D E s) = Source.label inp s :=
  Source.label_map_id inp _ s

/-- A source of the second graph, read in the composite, keeps its label. -/
theorem label_glue (s : Γ.Source κ E.Node) :
    Source.label inp (glue D E s) = Source.label mid s :=
  Source.label_subst (fun k ↦ (label_liftLeft D E _).trans (D.out_label k)) _ s

/-- Which of the two graphs a node of the composite comes from. -/
def side : (Σ f, CompNode D E f) → D.Nodes ⊕ E.Nodes
  | ⟨f, .inl n⟩ => .inl ⟨f, n⟩
  | ⟨f, .inr n⟩ => .inr ⟨f, n⟩

theorem side_injective : Function.Injective (side D E) := by
  rintro ⟨f, n | n⟩ ⟨f', n' | n'⟩ h <;> simp only [side] at h <;> cases h <;> rfl

/-- A source of the first graph never names a node of the second graph. -/
theorem liftLeft_ne_inr (s : Γ.Source ι D.Node) (g : Γ.Box) (m : E.Node g) (p : Γ.Out g) :
    liftLeft D E s ≠ .inr ⟨g, .inr m, p⟩ := by
  rcases s with i | ⟨g', n', p'⟩ <;> intro h <;> cases h

/-- A glued source that names a node of the second graph came from that node. -/
theorem eq_inr_of_glue_eq {s : Γ.Source κ E.Node} {g : Γ.Box} {m : E.Node g} {p : Γ.Out g}
    (h : glue D E s = .inr ⟨g, .inr m, p⟩) : s = .inr ⟨g, m, p⟩ := by
  rcases s with k | ⟨g', m', p'⟩
  · exact absurd h (liftLeft_ne_inr D E _ g m p)
  · cases h
    rfl

/-- **Composition of term graphs**: glue the outputs of `D` to the inputs of `E`. The nodes are
those of `D` and those of `E`. A port of `D` keeps its source. A port of `E` that read the input
`k` now reads the source of the output `k` of `D`. -/
def comp : TermGraph Γ inp outp where
  Node := CompNode D E
  finite := Finite.of_injective _ (side_injective D E)
  arg f n := Sum.elim (fun n j ↦ liftLeft D E (D.arg f n j)) (fun n j ↦ glue D E (E.arg f n j)) n
  arg_label f n j := by
    rcases n with n | n
    · exact (label_liftLeft D E _).trans (D.arg_label f n j)
    · exact (label_glue D E _).trans (E.arg_label f n j)
  out k := glue D E (E.out k)
  out_label k := (label_glue D E _).trans (E.out_label k)
  acyclic := by
    refine Subrelation.wf (r := InvImage (Sum.Lex D.Feeds E.Feeds) (side D E)) ?_
      (InvImage.wf _ (Sum.lex_wf D.feeds_wf E.feeds_wf))
    rintro ⟨g, m | m⟩ ⟨f, n | n⟩ ⟨j, p, h⟩
    · exact Sum.Lex.inl ⟨j, p, (Source.map_eq_inr_iff fun _ _ h ↦ Sum.inl.inj h).1 h⟩
    · exact Sum.Lex.sep _ _
    · exact absurd h (liftLeft_ne_inr D E _ g m p)
    · exact Sum.Lex.inr ⟨j, p, eq_inr_of_glue_eq D E h⟩

/-! ## Composition respects isomorphism -/

variable {D E} {D' : TermGraph Γ inp mid} {E' : TermGraph Γ mid outp}

/-- **Composition respects isomorphism**: isomorphic factors give isomorphic composites. So
composition is well defined in the free cd-category. -/
def Iso.comp (i : Iso D D') (i' : Iso E E') : Iso (D.comp E) (D'.comp E') where
  equiv f := Equiv.sumCongr (i.equiv f) (i'.equiv f)
  arg_equiv f n j := by
    rcases n with n | n
    · change liftLeft D' E' (D'.arg f (i.equiv f n) j) =
        Source.map _root_.id _ (liftLeft D E (D.arg f n j))
      rw [i.arg_equiv]
      rcases D.arg f n j with i₀ | ⟨g, m, p⟩ <;> rfl
    · change glue D' E' (E'.arg f (i'.equiv f n) j) =
        Source.map _root_.id _ (glue D E (E.arg f n j))
      rw [i'.arg_equiv]
      rcases E.arg f n j with k | ⟨g, m, p⟩
      · change liftLeft D' E' (D'.out k) = Source.map _root_.id _ (liftLeft D E (D.out k))
        rw [i.out_equiv]
        rcases D.out k with i₀ | ⟨g, m, p⟩ <;> rfl
      · rfl
  out_equiv l := by
    change glue D' E' (E'.out l) = Source.map _root_.id _ (glue D E (E.out l))
    rw [i'.out_equiv]
    rcases E.out l with k | ⟨g, m, p⟩
    · change liftLeft D' E' (D'.out k) = Source.map _root_.id _ (liftLeft D E (D.out k))
      rw [i.out_equiv]
      rcases D.out k with i₀ | ⟨g, m, p⟩ <;> rfl
    · rfl

/-! ## The unit and associativity laws -/

variable (D E)

/-- **Left unit law**, up to isomorphism: `D` is isomorphic to `id ≫ D`. -/
def idCompIso : Iso D ((id inp).comp D) where
  equiv f := (Equiv.emptySum PEmpty (D.Node f)).symm
  arg_equiv f n j := by
    change glue (id inp) D (D.arg f n j) = _
    rcases D.arg f n j with k | ⟨g, m, p⟩ <;> rfl
  out_equiv k := by
    change glue (id inp) D (D.out k) = _
    rcases D.out k with k | ⟨g, m, p⟩ <;> rfl

/-- **Right unit law**, up to isomorphism: `D` is isomorphic to `D ≫ id`. -/
def compIdIso : Iso D (D.comp (id mid)) where
  equiv f := (Equiv.sumEmpty (D.Node f) PEmpty).symm
  arg_equiv _ _ _ := rfl
  out_equiv _ := rfl

variable (F : TermGraph Γ outp last)

/-- Reassociating the nodes of a triple composite. -/
abbrev assocEquiv (f : Γ.Box) : CompNode (D.comp E) F f ≃ CompNode D (E.comp F) f :=
  Equiv.sumAssoc _ _ _

/-- A source of `D` reads the same in both bracketings of `D ≫ E ≫ F`. -/
theorem assoc_liftLeft (s : Γ.Source ι D.Node) :
    liftLeft D (E.comp F) s =
      Source.map _root_.id (fun g ↦ assocEquiv D E F g)
        (liftLeft (D.comp E) F (liftLeft D E s)) := by
  rcases s with i | ⟨g, m, p⟩ <;> rfl

/-- A source of `E` reads the same in both bracketings of `D ≫ E ≫ F`. -/
theorem assoc_mid (s : Γ.Source κ E.Node) :
    glue D (E.comp F) (liftLeft E F s) =
      Source.map _root_.id (fun g ↦ assocEquiv D E F g) (liftLeft (D.comp E) F (glue D E s)) := by
  rcases s with k | ⟨g, m, p⟩
  · exact assoc_liftLeft D E F (D.out k)
  · rfl

/-- A source of `F` reads the same in both bracketings of `D ≫ E ≫ F`. -/
theorem assoc_glue (s : Γ.Source μ F.Node) :
    glue D (E.comp F) (glue E F s) =
      Source.map _root_.id (fun g ↦ assocEquiv D E F g) (glue (D.comp E) F s) := by
  rcases s with k | ⟨g, m, p⟩
  · exact assoc_mid D E F (E.out k)
  · rfl

/-- **Associativity**, up to isomorphism: `(D ≫ E) ≫ F` is isomorphic to `D ≫ (E ≫ F)`. Both
have the nodes of `D`, `E` and `F`; only the bracketing of the node types differs. -/
def assocIso : Iso ((D.comp E).comp F) (D.comp (E.comp F)) where
  equiv := assocEquiv D E F
  arg_equiv f n j := by
    rcases n with (n | n) | n
    · exact assoc_liftLeft D E F (D.arg f n j)
    · exact assoc_mid D E F (E.arg f n j)
    · exact assoc_glue D E F (F.arg f n j)
  out_equiv l := assoc_glue D E F (F.out l)

/-! ## The meaning of a composite -/

variable (M : Γ.TypeModel.{u, v})

/-- **The identity term graph means the identity function.** -/
theorem interp_id : (id inp).interp M = fun x ↦ x := rfl

/-- A node of the first graph computes the same value in the composite. -/
theorem nodeVal_comp_inl (x : ∀ i, M.Val (inp i)) (n : D.Nodes) :
    (D.comp E).nodeVal M x ⟨n.1, .inl n.2⟩ = D.nodeVal M x n := by
  induction n using D.feeds_wf.induction with
  | h n ih =>
    rw [TermGraph.nodeVal_eq, TermGraph.nodeVal_eq]
    congr 1
    funext j
    rw [argVal_eq, argVal_eq]
    apply M.transport_eq_of_heq
    exact sourceVal_map_heq (D' := D.comp E) M x (fun _ ↦ Sum.inl) _
      fun g m p h ↦ ih ⟨g, m⟩ ⟨j, p, h⟩

/-- A source of the first graph carries the same value in the composite. -/
theorem sourceVal_liftLeft (x : ∀ i, M.Val (inp i)) (s : Γ.Source ι D.Node) :
    HEq ((D.comp E).sourceVal M x (liftLeft D E s)) (D.sourceVal M x s) :=
  sourceVal_map_heq (D' := D.comp E) M x _ s fun g m _ _ ↦ nodeVal_comp_inl D E M x ⟨g, m⟩

/-- A glued source carries the value it has in the second graph, run on the outputs of the
first graph, provided the node of the second graph it may name does. -/
theorem sourceVal_glue (x : ∀ i, M.Val (inp i)) (s : Γ.Source κ E.Node)
    (hs : ∀ g m p, s = .inr ⟨g, m, p⟩ →
      (D.comp E).nodeVal M x ⟨g, .inr m⟩ = E.nodeVal M (D.interp M x) ⟨g, m⟩) :
    HEq ((D.comp E).sourceVal M x (glue D E s)) (E.sourceVal M (D.interp M x) s) := by
  rcases s with k | ⟨g, m, p⟩
  · exact (sourceVal_liftLeft D E M x _).trans (M.transport_heq (D.out_label k) _).symm
  · exact heq_of_eq (congrFun (hs g m p rfl) p)

/-- A node of the second graph computes, in the composite, the value it has when run on the
outputs of the first graph. -/
theorem nodeVal_comp_inr (x : ∀ i, M.Val (inp i)) (n : E.Nodes) :
    (D.comp E).nodeVal M x ⟨n.1, .inr n.2⟩ = E.nodeVal M (D.interp M x) n := by
  induction n using E.feeds_wf.induction with
  | h n ih =>
    rw [TermGraph.nodeVal_eq, TermGraph.nodeVal_eq]
    congr 1
    funext j
    rw [argVal_eq, argVal_eq]
    apply M.transport_eq_of_heq
    exact sourceVal_glue D E M x _ fun g m p h ↦ ih ⟨g, m⟩ ⟨j, p, h⟩

/-- **The meaning of a composite is the composite of the meanings.** Running `D ≫ E` is running
`D`, then running `E` on its outputs. -/
theorem interp_comp : (D.comp E).interp M = fun x ↦ E.interp M (D.interp M x) := by
  funext x l
  apply M.transport_eq_of_heq
  exact sourceVal_glue D E M x _ fun g m _ _ ↦ nodeVal_comp_inr D E M x ⟨g, m⟩

end TermGraph

end CompositionalAbstraction.Free
