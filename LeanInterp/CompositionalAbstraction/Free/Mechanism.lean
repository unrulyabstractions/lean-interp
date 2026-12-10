import LeanInterp.CompositionalAbstraction.Free.Substitution

/-!
# Mechanism-level abstraction: the diagram half (Section 6.2, Proposition 67)

A constructive abstraction `(π, τ)` is **mechanism-level** when each high-level mechanism `c_X`
is implemented by a low-level diagram `π^S(c_X)` (Equation (50)), so that opening the low-level
model at `π(S)` gives the same diagram as applying `π^S` to the high-level model opened at `S`
(Equation (52)):

  `|π(Q)|_L = π^S(|Q|_H)` for every Do-query `Q`.

This file studies that equation of diagrams. Whether it holds depends on the structure category:
in `Cart(S)` copies of a deterministic box may be merged, in `Markov(S)` discarded boxes may be
deleted, and in `CD(S)` neither. Proposition 67 says that, for box images that are normalised
network diagrams, Equation (52) holds exactly when the partition `π` is

* **simple**, in `Cart(S)` (`square_cart_iff`);
* **extra-simple**, in `Markov(S)` (`square_markov_iff`);
* **extra-simple and full**, in `CD(S)`.

The `CD(S)` case of the paper is not quite right. Extra-simple and full are necessary
(`isExtraSimple_of_square_cd`, `isFull_of_square_cd`), but they are not sufficient: a counterexample
is in `Examples/FullNotEnough.lean`. The paper's proof claims that fullness makes every input of
`π^S(c_X)` reach an output, but a path into `π(X)` may run through the cell of another parent of
`X`, where the box image cuts it. We prove sufficiency under a stronger condition,
**strongly full** (`square_cd_of`): every low-level variable of the cell of a non-input parent `Y`
of `X` has an edge into a variable that reaches `π(X)` while avoiding `π(Pa(X))`.

## Encoding

* `OpenSignature`: the signature of an open causal model: a causal signature with finitely many
  variables, an acyclic graph, no parents for inputs, and a set of outputs.
* `OpenSignature.doDiagram T O`: the network diagram `|Q|` of the Do-query `Q = (O | V_in, Do(T))`,
  the model opened at `T` (Section 3.2.3). It is the normalised network diagram from `V_in ∪ T`
  to `O`.
* `Partition`: the cell map of a disjoint variable alignment (Definition 19) with its conditions
  on inputs and outputs.
* `Partition.alpha`, `IsSimple`, `IsExtraSimple`, `IsFull`: Definition 49, read off the
  signatures' graphs.
* `Partition.lowDo T O`: the low-level diagram `|π(Q)|_L`: the low-level model opened at
  `π(V_in ∪ T) = V_L^in ∪ π(T)`, with outputs `π(O)`.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

/-- The **signature of an open causal model** (Section 6.2): a causal signature with finitely
many variables, an acyclic causal graph, and a set of output variables. Inputs have no parents:
they have no mechanism. -/
structure OpenSignature extends CausalSignature.{u} where
  /-- There are finitely many variables. -/
  [finite : Finite Var]
  /-- The causal graph is acyclic. -/
  acyclic : toCausalSignature.IsAcyclic
  /-- An input variable has no parents. -/
  parents_input : ∀ V, IsInput V → parents V = []
  /-- The output variables `V_out`. -/
  IsOutput : Var → Prop

attribute [instance] OpenSignature.finite

namespace OpenSignature

variable (S : OpenSignature.{u})

/-- The input variables `V_in`. -/
def inputSet : Set S.Var := {V | S.IsInput V}

/-- No variable is its own parent: an edge `X → X` would be a cycle. -/
theorem not_mem_parentSet_self {X : S.Var} (hX : ¬ S.IsInput X) : X ∉ S.parentSet X :=
  fun h ↦ (S.acyclic.irrefl.irrefl X) ⟨h, hX⟩

/-- No edge enters an input. -/
theorem not_edge_input {V W : S.Var} (hW : S.IsInput W) : ¬ S.Edge V W :=
  fun h ↦ h.2 hW

/-- **The diagram of the Do-query `(O | V_in, Do(T))`** (Section 3.2.3): the model opened at `T`,
that is the normalised network diagram from `V_in ∪ T` to `O`. Its boxes are the variables that
reach `O` while avoiding `V_in ∪ T`. -/
noncomputable def doDiagram (T O : Set S.Var) : Diagram S.toCausalSignature (S.inputSet ∪ T) O :=
  Diagram.net S.acyclic fun _ h hV ↦ h.not_mem (Or.inl hV)

/-- The Do-query diagram is a network diagram. -/
theorem doDiagram_isNetwork (T O : Set S.Var) : (S.doDiagram T O).IsNetwork :=
  Diagram.net_isNetwork _ _

/-- The Do-query diagram is normalised. -/
theorem doDiagram_isNormalised (T O : Set S.Var) : (S.doDiagram T O).IsNormalised :=
  Diagram.net_isNormalised _ _

/-- A variable outside `V_in ∪ T` that lies in `O` has a box in the Do-query diagram, which feeds
the output `X`. -/
theorem doDiagram_out {T O : Set S.Var} {X : S.Var} (hXA : X ∉ S.inputSet ∪ T) (hXO : X ∈ O) :
    (S.doDiagram T O).out ⟨X, hXO⟩ = Sum.inr ⟨X, X, hXO, ReflTransGen.refl, hXA⟩ := by
  classical
  simp [doDiagram, Diagram.net, hXA]

/-- In the Do-query diagram, a box reads a parent `Y` outside `V_in ∪ T` from the box of `Y`. -/
theorem doDiagram_arg {T O : Set S.Var} (n : (S.doDiagram T O).Node) {Y : S.Var}
    (hY : Y ∈ S.parents n.val) (hYA : Y ∉ S.inputSet ∪ T) :
    ∃ m : (S.doDiagram T O).Node, m.val = Y ∧ (S.doDiagram T O).arg n Y hY = Sum.inr m := by
  classical
  refine ⟨⟨Y, n.property.head hYA ⟨hY, (S.doDiagram T O).label_box n⟩⟩, rfl, ?_⟩
  simp [doDiagram, Diagram.net, hYA]

end OpenSignature

/-- A **partition** of the low-level variables among the high-level ones (Definition 19, the part
about variables): each low-level variable has at most one owner, so the cells `π(X)` are
disjoint. The cells of the high-level inputs are exactly the low-level inputs, and the cells of
high-level outputs consist of low-level outputs. -/
structure Partition (L H : OpenSignature.{u}) where
  /-- The owner of each low-level variable, if any. -/
  cell : L.Var → Option H.Var
  /-- `π(V_H^in) = V_L^in`. -/
  input_iff : ∀ v, L.IsInput v ↔ ∃ X, H.IsInput X ∧ cell v = some X
  /-- `π(V_H^out) ⊆ V_L^out`. -/
  output_of : ∀ v X, cell v = some X → H.IsOutput X → L.IsOutput v

namespace Partition

variable {L H : OpenSignature.{u}} (π : Partition L H)

/-- The cell `π(P)` of a set of high-level variables. -/
abbrev cells (P : Set H.Var) : Set L.Var := cellSet π.cell P

/-- The cells of the high-level inputs and of `T` are the low-level inputs and the cells of `T`. -/
theorem cells_inputs_union (T : Set H.Var) :
    π.cells (H.inputSet ∪ T) = L.inputSet ∪ π.cells T := by
  ext v
  simp only [cellSet, Set.mem_union, Set.mem_ofPred_eq, OpenSignature.inputSet, π.input_iff]
  constructor
  · rintro ⟨X, hX | hX, h⟩
    · exact Or.inl ⟨X, hX, h⟩
    · exact Or.inr ⟨X, hX, h⟩
  · rintro (⟨X, hX, h⟩ | ⟨X, hX, h⟩)
    · exact ⟨X, Or.inl hX, h⟩
    · exact ⟨X, Or.inr hX, h⟩

/-- A low-level variable outside `π(V_in ∪ T)` is not an input. -/
theorem not_input_of_not_mem {T : Set H.Var} {v : L.Var} (hv : v ∉ π.cells (H.inputSet ∪ T)) :
    ¬ L.IsInput v := by
  rw [cells_inputs_union] at hv
  exact fun h ↦ hv (Or.inl h)

/-- A low-level variable in the cell of a non-input is not an input. -/
theorem not_input_of_cell {v : L.Var} {X : H.Var} (hv : π.cell v = some X)
    (hX : ¬ H.IsInput X) : ¬ L.IsInput v := by
  rw [π.input_iff]
  rintro ⟨X', hX', h⟩
  rw [hv] at h
  cases h
  exact hX hX'

/-- **The low-level Do-query diagram `|π(Q)|_L`** for the high-level query
`Q = (O | V_in, Do(T))`: the low-level model opened at `π(V_in ∪ T) = V_L^in ∪ π(T)`
(`cells_inputs_union`), with outputs `π(O)`. -/
noncomputable def lowDo (T O : Set H.Var) :
    Diagram L.toCausalSignature (π.cells (H.inputSet ∪ T)) (π.cells O) :=
  Diagram.net L.acyclic fun _ h ↦ π.not_input_of_not_mem h.not_mem

/-- The low-level Do-query diagram is a network diagram. -/
theorem lowDo_isNetwork (T O : Set H.Var) : (π.lowDo T O).IsNetwork :=
  Diagram.net_isNetwork _ _

/-- The low-level Do-query diagram is normalised. -/
theorem lowDo_isNormalised (T O : Set H.Var) : (π.lowDo T O).IsNormalised :=
  Diagram.net_isNormalised _ _

/-! ## Definition 49 -/

/-- **Definition 49, `α(X)`.** The low-level variables with a directed path into `π(X)` that does
not pass through `π(Pa(X))`. -/
def alpha (X : H.Var) : Set L.Var :=
  {Z | L.ReachesAvoiding (π.cells (H.parentSet X)) (π.cells {X}) Z}

/-- **Definition 49, simple.** `α(X) ∩ π(Y) = ∅` for `X ≠ Y`. -/
def IsSimple : Prop := ∀ X Y, X ≠ Y → Disjoint (π.alpha X) (π.cells {Y})

/-- **Definition 49, extra-simple.** `α(X) ∩ α(Y) = ∅` for `X ≠ Y`. -/
def IsExtraSimple : Prop := ∀ X Y, X ≠ Y → Disjoint (π.alpha X) (π.alpha Y)

/-- **Definition 49, full.** For every non-input `X`, every low-level variable in the cell of a
non-input parent of `X` has a directed path into `π(X)`. -/
def IsFull : Prop :=
  ∀ X, ¬ H.IsInput X → ∀ Y ∈ H.parentSet X, ¬ H.IsInput Y → ∀ v ∈ π.cells {Y},
    ∃ x ∈ π.cells {X}, ReflTransGen L.Edge v x

/-- **Strongly full** (our correction of "full" for `CD(S)`). For every non-input `X`, every
low-level variable `v` in the cell of a non-input parent of `X` has an edge into a variable that
reaches `π(X)` while avoiding `π(Pa(X))`. So `v` is read by the box image `π^S(c_X)`. -/
def IsStronglyFull : Prop :=
  ∀ X, ¬ H.IsInput X → ∀ Y ∈ H.parentSet X, ¬ H.IsInput Y → ∀ v ∈ π.cells {Y},
    ∃ z, L.Edge v z ∧ z ∈ π.alpha X

/-- **Footnote 35.** `π(X) ⊆ α(X)`: a path of length zero does not pass through `π(Pa(X))`,
because `X` is not its own parent. -/
theorem cells_subset_alpha (X : H.Var) : π.cells {X} ⊆ π.alpha X := by
  intro v hv
  have hvX : π.cell v = some X := mem_cellSet_singleton.1 hv
  refine ⟨v, hv, ReflTransGen.refl, ?_⟩
  rintro ⟨Y, hY, hvY⟩
  rw [hvX] at hvY
  cases hvY
  by_cases hX : H.IsInput X
  · simp [CausalSignature.parentSet, H.parents_input X hX] at hY
  · exact H.not_mem_parentSet_self hX hY

/-- Extra-simple implies simple. -/
theorem IsExtraSimple.isSimple {π : Partition L H} (h : π.IsExtraSimple) : π.IsSimple :=
  fun X Y hXY ↦ (h X Y hXY).mono_right (π.cells_subset_alpha Y)

/-- Strongly full implies full. -/
theorem IsStronglyFull.isFull {π : Partition L H} (h : π.IsStronglyFull) : π.IsFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨z, hvz, x, hx, hzx, -⟩ := h X hX Y hY hYin v hv
  exact ⟨x, hx, ReflTransGen.head hvz (hzx.lift id fun _ _ h ↦ h.2)⟩

/-! ## Box maps whose images are normalised network diagrams -/

/-- A box map whose every image `π^S(c_X)` is a normalised network diagram `π(Pa(X)) → π(X)`.
This is the condition on the box images in Definition 50 (structurally well-behaved cd-functor). -/
def IsNormalisedNetworkMap (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell) : Prop :=
  ∀ X hX, (F X hX).IsNetwork ∧ (F X hX).IsNormalised

variable {π}

/-- The boxes of a normalised network image `π^S(c_X)` lie in `α(X)`. -/
theorem label_mem_alpha {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) {X : H.Var} (hX : ¬ H.IsInput X) (k : (F X hX).Node) :
    (F X hX).label k ∈ π.alpha X := by
  have := Diagram.range_label_eq (hF X hX).1 (hF X hX).2
  change _ ∈ {V | _}
  rw [← this]
  exact Set.mem_range_self k

/-- **Remark 56, the diagram half.** A normalised network diagram `π(Pa(X)) → π(X)` exists
exactly when `α(X)` contains no low-level input. -/
theorem exists_boxImage_iff (X : H.Var) :
    (∃ D : Diagram L.toCausalSignature (π.cells (H.parentSet X)) (π.cells {X}),
      D.IsNetwork ∧ D.IsNormalised) ↔ ∀ v ∈ π.alpha X, ¬ L.IsInput v :=
  Diagram.exists_normalisedNetwork_iff L.acyclic

/-- If the box images are normalised network diagrams, no `α(X)` of a non-input `X` contains a
low-level input. -/
theorem not_input_of_mem_alpha {F : BoxMap L.toCausalSignature H.toCausalSignature π.cell}
    (hF : π.IsNormalisedNetworkMap F) {X : H.Var} (hX : ¬ H.IsInput X) {v : L.Var}
    (hv : v ∈ π.alpha X) : ¬ L.IsInput v :=
  (exists_boxImage_iff X).1 ⟨F X hX, hF X hX⟩ v hv

/-- For an input `X`, `α(X) ⊆ π(X)`: no edge enters a low-level input, so a path into the cell of
an input has length zero. -/
theorem alpha_subset_of_input {X : H.Var} (hX : H.IsInput X) : π.alpha X ⊆ π.cells {X} := by
  rintro v ⟨x, hx, hp, -⟩
  rcases hp.cases_tail with rfl | ⟨c, -, -, hcx⟩
  · exact hx
  · have hxin : L.IsInput x := (π.input_iff x).2 ⟨X, hX, mem_cellSet_singleton.1 hx⟩
    exact absurd hcx (L.not_edge_input hxin)

/-! ## Equation (52) in the three structure categories -/

variable (π)

/-- The **Do-queries** `(O | V_in, Do(T))` of `Do(V_H)`: `T` consists of non-inputs and `O` of
outputs. -/
def IsDoQuery (T O : Set H.Var) : Prop := (∀ X ∈ T, ¬ H.IsInput X) ∧ ∀ X ∈ O, H.IsOutput X

variable (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell)

/-- **Equation (52) in `Cart(S)`**: for every Do-query `Q`, `π^S(|Q|_H) = |π(Q)|_L` in the free
Cartesian category. -/
def SquareCart : Prop :=
  ∀ T O, IsDoQuery T O → ((H.doDiagram T O).subst F).CartEq (π.lowDo T O)

/-- **Equation (52) in `Markov(S)`**. -/
def SquareMarkov : Prop :=
  ∀ T O, IsDoQuery T O → ((H.doDiagram T O).subst F).MarkovEq (π.lowDo T O)

/-- **Equation (52) in `CD(S)`**: the two diagrams are isomorphic term graphs. -/
def SquareCD : Prop :=
  ∀ T O, IsDoQuery T O → Nonempty (Diagram.Iso ((H.doDiagram T O).subst F) (π.lowDo T O))

variable {π F}

/-- Under simplicity, no box of `π^S(D)` lies in the cell of an input of `D`, as long as no box
of `D` is an input of `D`. -/
theorem subst_label_not_mem (hF : π.IsNormalisedNetworkMap F) (hs : π.IsSimple)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hD : ∀ n, D.label n ∉ A)
    (p : (D.subst F).Node) : (D.subst F).label p ∉ π.cells A := by
  rintro ⟨Y, hY, hpY⟩
  have hα := label_mem_alpha hF (D.label_box p.1) p.2
  have hne : D.label p.1 ≠ Y := fun h ↦ hD p.1 (h ▸ hY)
  exact Set.disjoint_left.1 (hs _ _ hne) hα (mem_cellSet_singleton.2 hpY)

/-- Under extra-simplicity, `π^S` sends network diagrams to network diagrams: two copies of the
same low-level box would lie in `α(X) ∩ α(Y)` for two different boxes `X ≠ Y` of `D`. -/
theorem subst_isNetwork (hF : π.IsNormalisedNetworkMap F) (hes : π.IsExtraSimple)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hD : D.IsNetwork) :
    (D.subst F).IsNetwork := by
  refine ⟨?_, subst_label_not_mem hF hes.isSimple D hD.2⟩
  rintro ⟨n, k⟩ ⟨n', k'⟩ h
  by_cases hnn' : n = n'
  · subst hnn'
    have : k = k' := (hF _ _).1.1 h
    rw [this]
  · have hl : D.label n ≠ D.label n' := fun h' ↦ hnn' (hD.1 h')
    exact absurd (label_mem_alpha hF (D.label_box n') k') (Set.disjoint_left.1 (hes _ _ hl)
      (h ▸ label_mem_alpha hF (D.label_box n) k))

/-- **Proposition 67, `Cart(S)`, sufficiency.** If the box images are normalised network diagrams
and `π` is simple, Equation (52) holds in `Cart(S)`: both diagrams use no box of a variable in
`π(V_in ∪ T)`, and such a diagram is unique in `Cart(S)` (Lemma 66 (4)). -/
theorem square_cart_of_isSimple (hF : π.IsNormalisedNetworkMap F) (hs : π.IsSimple) :
    π.SquareCart F := fun T O _ ↦
  Diagram.cartEq_of_avoids
    (subst_label_not_mem hF hs (H.doDiagram T O) (H.doDiagram_isNetwork T O).2)
    (π.lowDo_isNetwork T O).2

/-- The node of a Do-query diagram for an output variable outside `V_in ∪ T`. -/
abbrev doNode {T O : Set H.Var} {X : H.Var} (hXA : X ∉ H.inputSet ∪ T) (hXO : X ∈ O) :
    (H.doDiagram T O).Node :=
  ⟨X, X, hXO, ReflTransGen.refl, hXA⟩

/-- If `v ∈ α(X)` and `X` is an output box of the Do-query diagram `D`, then `π^S(D)` has a copy
of the box `c_v` that feeds an output in `π(X)` through a chain of boxes. -/
theorem exists_subst_node_of_alpha {T O : Set H.Var}
    {X : H.Var} (hXA : X ∉ H.inputSet ∪ T) (hXO : X ∈ O) {v : L.Var} (hv : v ∈ π.alpha X) :
    ∃ (k : ((H.doDiagram T O).img F (doNode hXA hXO)).Node) (b : π.cells O)
      (m : ((H.doDiagram T O).subst F).Node),
      ((H.doDiagram T O).subst F).out b = Sum.inr m ∧
      ((H.doDiagram T O).subst F).label ⟨doNode hXA hXO, k⟩ = v ∧
      ReflTransGen ((H.doDiagram T O).subst F).Feeds ⟨doNode hXA hXO, k⟩ m := by
  obtain ⟨x, hx, hp⟩ := hv
  have hX : ¬ H.IsInput X := fun h ↦ hXA (Or.inl h)
  obtain ⟨kv, k₀, hk₀, hkv, hkk⟩ :=
    ((H.doDiagram T O).img F (doNode hXA hXO)).exists_node_of_pathAvoiding (b := ⟨x, hx⟩) hp
  have hxX : π.cell x = some X := mem_cellSet_singleton.1 hx
  refine ⟨kv, ⟨x, X, hXO, hxX⟩, ⟨doNode hXA hXO, k₀⟩, ?_, hkv, ?_⟩
  · exact Diagram.subst_out_eq F _ (H.doDiagram_out hXA hXO) hxX hk₀ _
  · exact Diagram.subst_feeds_inner_rtg F _ hkk

/-- **Proposition 67, `Cart(S)`, necessity.** If the box images are normalised network diagrams,
every high-level non-input is an output, and Equation (52) holds in `Cart(S)`, then `π` is simple.
If `v ∈ α(X) ∩ π(Y)`, the query `(X | V_in, Do(Pa(X) \ V_in ∪ {Y}))` separates the two sides:
`π^S(c_X)` contains the box `c_v`, while `v` is an input of `|π(Q)|_L`. -/
theorem isSimple_of_square_cart (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCart F) : π.IsSimple := by
  intro X Y hXY
  rw [Set.disjoint_left]
  intro v hvα hvY
  have hvY' : π.cell v = some Y := mem_cellSet_singleton.1 hvY
  by_cases hX : H.IsInput X
  · have := mem_cellSet_singleton.1 (alpha_subset_of_input hX hvα)
    rw [hvY'] at this
    exact hXY (Option.some_injective _ this).symm
  by_cases hY : H.IsInput Y
  · exact not_input_of_mem_alpha hF hX hvα ((π.input_iff v).2 ⟨Y, hY, hvY'⟩)
  let T : Set H.Var := (H.parentSet X \ H.inputSet) ∪ {Y}
  have hXA : X ∉ H.inputSet ∪ T := by
    rintro (hXin | (⟨hXpa, -⟩ | hXY'))
    · exact hX hXin
    · exact H.not_mem_parentSet_self hX hXpa
    · exact hXY hXY'
  have hq : IsDoQuery T {X} := ⟨by
    rintro Z (⟨-, hZ⟩ | rfl)
    · exact hZ
    · exact hY, by rintro Z rfl; exact hout Z hX⟩
  obtain ⟨k, b, m, hm, hk, hkm⟩ :=
    exists_subst_node_of_alpha (F := F) (O := {X}) hXA (Set.mem_singleton X) hvα
  refine Diagram.not_cartEq_of_hasBox hm hk hkm ?_ (h T {X} hq)
  intro n' hn'
  have hn'v : n'.val = v := hn'
  exact n'.property.not_mem (hn'v ▸ ⟨Y, Or.inr (Or.inr rfl), hvY'⟩)

/-- **Proposition 67, `Markov(S)`, sufficiency.** If the box images are normalised network
diagrams and `π` is extra-simple, Equation (52) holds in `Markov(S)`: `π^S(|Q|_H)` is a network
diagram with the boundary of `|π(Q)|_L`, and two such diagrams are equal in `Markov(S)`
(Lemma 66 (3)). -/
theorem square_markov_of_isExtraSimple (hF : π.IsNormalisedNetworkMap F)
    (hes : π.IsExtraSimple) : π.SquareMarkov F := fun T O _ ↦
  Diagram.markovEq_of_isNetwork
    (subst_isNetwork hF hes (H.doDiagram T O) (H.doDiagram_isNetwork T O))
    (π.lowDo_isNetwork T O)

/-- If `v` lies in `α(X)` and `α(Y)` for two different non-inputs, the query with outputs
`{X, Y}` that opens the model at the other non-input parents of `X` and `Y` gives a diagram
`π^S(|Q|_H)` with two different copies of the box `c_v`, both with a path to an output. -/
theorem exists_two_copies
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) {X Y : H.Var} (hXY : X ≠ Y)
    (hX : ¬ H.IsInput X) (hY : ¬ H.IsInput Y) {v : L.Var} (hvX : v ∈ π.alpha X)
    (hvY : v ∈ π.alpha Y) :
    ∃ T O, IsDoQuery T O ∧ ∃ p p' : ((H.doDiagram T O).subst F).Node, p ≠ p' ∧
      ((H.doDiagram T O).subst F).label p = v ∧ ((H.doDiagram T O).subst F).label p' = v ∧
      ((H.doDiagram T O).subst F).Reaches p ∧ ((H.doDiagram T O).subst F).Reaches p' := by
  let T : Set H.Var := ((H.parentSet X ∪ H.parentSet Y) \ H.inputSet) \ {X, Y}
  have hXA : X ∉ H.inputSet ∪ T := by
    rintro (hXin | ⟨-, hXT⟩)
    · exact hX hXin
    · exact hXT (Or.inl rfl)
  have hYA : Y ∉ H.inputSet ∪ T := by
    rintro (hYin | ⟨-, hYT⟩)
    · exact hY hYin
    · exact hYT (Or.inr rfl)
  have hq : IsDoQuery T {X, Y} := ⟨fun Z hZ ↦ hZ.1.2, by
    rintro Z (rfl | rfl)
    · exact hout Z hX
    · exact hout Z hY⟩
  obtain ⟨k, b, m, hm, hk, hkm⟩ :=
    exists_subst_node_of_alpha (F := F) (O := {X, Y}) hXA (Or.inl rfl) hvX
  obtain ⟨k', b', m', hm', hk', hkm'⟩ :=
    exists_subst_node_of_alpha (F := F) (O := {X, Y}) hYA (Or.inr rfl) hvY
  refine ⟨T, {X, Y}, hq, ⟨_, k⟩, ⟨_, k'⟩, ?_, hk, hk', ⟨b, m, hm, hkm⟩, ⟨b', m', hm', hkm'⟩⟩
  intro hpp
  have := congrArg (fun p : ((H.doDiagram T {X, Y}).subst F).Node ↦ p.1.val) hpp
  exact hXY this

/-- Two different nodes with the same label rule out a network diagram. -/
theorem not_isNetwork_of_two_copies {A B : Set L.Var} {D : Diagram L.toCausalSignature A B}
    {p p' : D.Node} (hpp' : p ≠ p') (h : D.label p = D.label p') : ¬ D.IsNetwork :=
  fun hD ↦ hpp' (hD.1 h)

/-- Extra-simplicity follows if no Do-query diagram `π^S(|Q|_H)` has two different copies of a
box that both have a path to an output. The cases where `X` or `Y` is an input reduce to
`π(X) ∩ π(Y) = ∅` and to Remark 56. -/
theorem isExtraSimple_of_no_two_copies (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X)
    (hno : ∀ T O, IsDoQuery T O → ∀ p p' : ((H.doDiagram T O).subst F).Node, p ≠ p' →
      ((H.doDiagram T O).subst F).label p = ((H.doDiagram T O).subst F).label p' →
      ((H.doDiagram T O).subst F).Reaches p → ((H.doDiagram T O).subst F).Reaches p' → False) :
    π.IsExtraSimple := by
  intro X Y hXY
  rw [Set.disjoint_left]
  intro v hvX hvY
  by_cases hX : H.IsInput X
  · have hv := mem_cellSet_singleton.1 (alpha_subset_of_input hX hvX)
    by_cases hY : H.IsInput Y
    · have hv' := mem_cellSet_singleton.1 (alpha_subset_of_input hY hvY)
      rw [hv] at hv'
      exact hXY (Option.some_injective _ hv')
    · exact not_input_of_mem_alpha hF hY hvY ((π.input_iff v).2 ⟨X, hX, hv⟩)
  by_cases hY : H.IsInput Y
  · exact not_input_of_mem_alpha hF hX hvX
      ((π.input_iff v).2 ⟨Y, hY, mem_cellSet_singleton.1 (alpha_subset_of_input hY hvY)⟩)
  obtain ⟨T, O, hq, p, p', hpp', hp, hp', hr, hr'⟩ :=
    exists_two_copies (F := F) hout hXY hX hY hvX hvY
  exact hno T O hq p p' hpp' (hp.trans hp'.symm) hr hr'

/-- **Proposition 67, `Markov(S)`, necessity.** If the box images are normalised network
diagrams, every high-level non-input is an output, and Equation (52) holds in `Markov(S)`, then
`π` is extra-simple. -/
theorem isExtraSimple_of_square_markov (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareMarkov F) : π.IsExtraSimple := by
  refine isExtraSimple_of_no_two_copies hF hout fun T O hq p p' hpp' hl hr hr' ↦ ?_
  obtain ⟨i⟩ := h T O hq
  have hnet := i.isNetwork (Diagram.prune_isNetwork (π.lowDo_isNetwork T O))
  refine not_isNetwork_of_two_copies (D := ((H.doDiagram T O).subst F).prune)
    (p := ⟨p, hr⟩) (p' := ⟨p', hr'⟩) ?_ hl hnet
  intro h'
  exact hpp' (congrArg Subtype.val h')

/-- **Proposition 67, `Cart(S)`.** For box images that are normalised network diagrams, and when
every high-level non-input is an output, Equation (52) holds in `Cart(S)` exactly when `π` is
simple. -/
theorem square_cart_iff (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) : π.SquareCart F ↔ π.IsSimple :=
  ⟨isSimple_of_square_cart hF hout, square_cart_of_isSimple hF⟩

/-- **Proposition 67, `Markov(S)`.** For box images that are normalised network diagrams, and
when every high-level non-input is an output, Equation (52) holds in `Markov(S)` exactly when `π`
is extra-simple. -/
theorem square_markov_iff (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) : π.SquareMarkov F ↔ π.IsExtraSimple :=
  ⟨isExtraSimple_of_square_markov hF hout, square_markov_of_isExtraSimple hF⟩

/-! ## The `CD(S)` case -/

/-- **Proposition 67, `CD(S)`, necessity of extra-simplicity.** -/
theorem isExtraSimple_of_square_cd (hF : π.IsNormalisedNetworkMap F)
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsExtraSimple := by
  refine isExtraSimple_of_no_two_copies hF hout fun T O hq p p' hpp' hl _ _ ↦ ?_
  obtain ⟨i⟩ := h T O hq
  exact not_isNetwork_of_two_copies hpp' hl (i.isNetwork (π.lowDo_isNetwork T O))

/-- **Proposition 67, `CD(S)`, necessity of fullness.** If `v ∈ π(Y)` has no path into `π(X)`
for a non-input parent `Y` of `X`, the query with output `X` that opens the model at the other
non-input parents of `X` and `Y` contains `π^S(c_Y)`, whose box `c_v` has no path to an output.
So `π^S(|Q|_H)` is not normalised, unlike `|π(Q)|_L`. -/
theorem isFull_of_square_cd
    (hout : ∀ X, ¬ H.IsInput X → H.IsOutput X) (h : π.SquareCD F) : π.IsFull := by
  intro X hX Y hYpa hY v hv
  by_contra hno
  let T : Set H.Var := ((H.parentSet Y ∪ H.parentSet X) \ H.inputSet) \ {X, Y}
  have hXA : X ∉ H.inputSet ∪ T := by
    rintro (hXin | ⟨-, hXT⟩)
    · exact hX hXin
    · exact hXT (Or.inl rfl)
  have hYA : Y ∉ H.inputSet ∪ T := by
    rintro (hYin | ⟨-, hYT⟩)
    · exact hY hYin
    · exact hYT (Or.inr rfl)
  have hq : IsDoQuery T {X} := ⟨fun Z hZ ↦ hZ.1.2, by rintro Z rfl; exact hout Z hX⟩
  obtain ⟨m, hmY, -⟩ := H.doDiagram_arg (doNode hXA (Set.mem_singleton X)) hYpa hYA
  have hvm : π.cell v = some ((H.doDiagram T {X}).label m) := by
    rw [mem_cellSet_singleton.1 hv]; exact congrArg some hmY.symm
  obtain ⟨kv, hkv⟩ : ∃ kv, ((H.doDiagram T {X}).img F m).out
      ⟨v, mem_cellSet_singleton.2 hvm⟩ = Sum.inr kv := by
    have hsrc := ((H.doDiagram T {X}).img F m).srcVar_out ⟨v, mem_cellSet_singleton.2 hvm⟩
    cases hc : ((H.doDiagram T {X}).img F m).out ⟨v, mem_cellSet_singleton.2 hvm⟩ with
    | inr k => exact ⟨k, rfl⟩
    | inl w =>
      rw [hc, Diagram.srcVar_inl] at hsrc
      obtain ⟨Z, hZ, hwZ⟩ := w.property
      rw [hsrc, hvm] at hwZ
      cases hwZ
      exact absurd hZ (H.not_mem_parentSet_self ((H.doDiagram T {X}).label_box m))
  have hlab : ((H.doDiagram T {X}).subst F).label ⟨m, kv⟩ = v := by
    have hsrc := ((H.doDiagram T {X}).img F m).srcVar_out ⟨v, mem_cellSet_singleton.2 hvm⟩
    rwa [hkv] at hsrc
  obtain ⟨i⟩ := h T {X} hq
  obtain ⟨b, hb⟩ := Diagram.reaches_edgePath _ (i.isNormalised (π.lowDo_isNormalised T {X}) ⟨m, kv⟩)
  obtain ⟨Z, hZ, hbZ⟩ := b.property
  exact hno ⟨b.val, mem_cellSet_singleton.2 (hZ ▸ hbZ), hlab ▸ hb⟩

/-- **Normalisation under strong fullness.** If the box images are normalised network diagrams
and `π` is strongly full, then `π^S` sends normalised network diagrams to normalised diagrams.
Each output wire `w ∈ π(Y)` of a box image `π^S(c_Y)` is read by the image `π^S(c_X)` of the next
box `c_X` on the path of `Y` to an output, so its boxes keep their path to an output. -/
theorem subst_isNormalised (hF : π.IsNormalisedNetworkMap F) (hsf : π.IsStronglyFull)
    {A B : Set H.Var} (D : Diagram H.toCausalSignature A B) (hDN : D.IsNormalised) :
    (D.subst F).IsNormalised := by
  suffices key : ∀ n (w : π.cells {D.label n}) k₀, (D.img F n).out w = Sum.inr k₀ →
      (D.subst F).Reaches ⟨n, k₀⟩ by
    rintro ⟨n, k⟩
    obtain ⟨w, k₀, hk₀, hkk₀⟩ := (hF _ _).2 k
    exact Diagram.reaches_of_reflTransGen _ (Diagram.subst_feeds_inner_rtg F D hkk₀)
      (key n w k₀ hk₀)
  intro n
  obtain ⟨b, m, hm, hnm⟩ := hDN n
  induction hnm using ReflTransGen.head_induction_on with
  | refl =>
    intro w k₀ hk₀
    have hw : π.cell w.val = some (D.label m) := mem_cellSet_singleton.1 w.property
    have hmb : D.label m = b.val := by have := D.srcVar_out b; rwa [hm] at this
    refine ⟨⟨w.val, b.val, b.property, hw.trans (congrArg some hmb)⟩, ⟨m, k₀⟩, ?_,
      ReflTransGen.refl⟩
    exact Diagram.subst_out_eq F D hm hw hk₀ _
  | @head n n' hnn' _ ih =>
    intro w k₀ hk₀
    obtain ⟨Y, hY, hYarg⟩ := hnn'
    have hYn : D.label n = Y := by
      have := D.srcVar_arg n' Y hY
      rwa [hYarg, Diagram.srcVar_inr] at this
    have hw : π.cell w.val = some (D.label n) := mem_cellSet_singleton.1 w.property
    obtain ⟨z, hwz, x, hx, hp⟩ := hsf (D.label n') (D.label_box n') Y hY (hYn ▸ D.label_box n)
      w.val (mem_cellSet_singleton.2 (hw.trans (congrArg some hYn)))
    obtain ⟨kz, kx, hkx, hkz, hkzx⟩ :=
      (D.img F n').exists_node_of_pathAvoiding (b := ⟨x, hx⟩) hp
    have hwpa : w.val ∈ L.parents ((D.img F n').label kz) := hkz ▸ hwz.1
    have hwin : w.val ∈ π.cells (H.parentSet (D.label n')) :=
      ⟨Y, hY, hw.trans (congrArg some hYn)⟩
    obtain ⟨x', hx'arg, hx'w⟩ : ∃ x', (D.img F n').arg kz w.val hwpa = Sum.inl x' ∧
        x'.val = w.val := by
      have hsrc := (D.img F n').srcVar_arg kz w.val hwpa
      cases hc : (D.img F n').arg kz w.val hwpa with
      | inl x' => rw [hc, Diagram.srcVar_inl] at hsrc; exact ⟨x', rfl, hsrc⟩
      | inr k'' =>
        rw [hc, Diagram.srcVar_inr] at hsrc
        exact absurd (hsrc ▸ hwin) ((hF _ _).1.2 k'')
    have hfeed : (D.subst F).Feeds ⟨n, k₀⟩ ⟨n', kz⟩ := by
      refine Diagram.subst_feeds_cross F D hYarg hx'arg (hx'w ▸ hw) ?_
      rw [← hk₀]
      congr 1
      exact Subtype.ext hx'w
    exact Diagram.reaches_of_reflTransGen _ (ReflTransGen.head hfeed
      (Diagram.subst_feeds_inner_rtg F D hkzx)) (ih ⟨x, hx⟩ kx hkx)

/-- **Proposition 67, `CD(S)`, sufficiency (corrected).** If the box images are normalised
network diagrams and `π` is extra-simple and strongly full, Equation (52) holds in `CD(S)`:
`π^S(|Q|_H)` is then a normalised network diagram with the boundary of `|π(Q)|_L`, and such a
diagram is unique (Lemma 66 (3)). -/
theorem square_cd_of (hF : π.IsNormalisedNetworkMap F) (hes : π.IsExtraSimple)
    (hsf : π.IsStronglyFull) : π.SquareCD F := fun T O _ ↦
  Diagram.nonempty_iso_of_normalisedNetwork
    (subst_isNetwork hF hes (H.doDiagram T O) (H.doDiagram_isNetwork T O))
    (subst_isNormalised hF hsf (H.doDiagram T O) (H.doDiagram_isNormalised T O))
    (π.lowDo_isNetwork T O) (π.lowDo_isNormalised T O)

end Partition

end CompositionalAbstraction.Free
