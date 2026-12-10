import LeanInterp.CompositionalAbstraction.Free.Substitution

/-!
# Partitions of an open causal model and Definition 49 (Section 6.2)

A constructive abstraction `(π, τ)` partitions the low-level variables among the high-level ones:
each high-level `X` owns a cell `π(X)`. Section 6.2 asks when such a partition lifts to the
mechanisms. The answer depends on graph conditions on the partition (Definition 49), defined here.

**Plain intuition.** `α(X)` is everything at the low level that computes `π(X)` from the cells of
the parents of `X`: the low-level variables with a path into `π(X)` that does not pass through
`π(Pa(X))`. The partition is **simple** when no `α(X)` meets another cell, **extra-simple** when
the sets `α(X)` are disjoint, and **full** when every variable in the cell of a non-input parent of
`X` has a path into `π(X)`.

## Main declarations

* `OpenSignature`: the signature of an open causal model, with finitely many variables, an acyclic
  graph, no parents for inputs, and a set of outputs.
* `OpenSignature.doDiagram T O`: the network diagram `|Q|` of the Do-query
  `Q = (O | V_in, Do(T))`, the model opened at `T` (Section 3.2.3).
* `Partition`: the cell map of a disjoint variable alignment (Definition 19) with its conditions
  on inputs and outputs.
* `Partition.lowDo T O`: the low-level diagram `|π(Q)|_L`.
* `Partition.alpha`, `IsSimple`, `IsExtraSimple`, `IsFull`, `IsStronglyFull`: Definition 49, read
  off the signatures' graphs, and our strengthening of fullness.
* `Partition.cells_subset_alpha`: footnote 35.
* `Partition.IsNormalisedNetworkMap`, `Partition.exists_boxImage_iff`: box images that are
  normalised network diagrams, and Remark 56.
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

end Partition

end CompositionalAbstraction.Free
