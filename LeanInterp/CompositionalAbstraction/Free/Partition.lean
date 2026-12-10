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
* `Partition.alpha`, `IsSimple`, `IsExtraSimple`, `IsFull`: Definition 49, read off the
  signatures' graphs.
* `Partition.IsStronglyFull`, `Partition.IsBoxFull`: two strengthenings of fullness for `CD(S)`.
  Box-fullness is the exact condition (`Free/MechanismCD.lean`).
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

/-- **Box-full** (our exact condition for `CD(S)`). For every non-input `X` and every non-input
parent `Y` of `X`, every `v ∈ α(Y)` has a path that avoids `π(Pa(Y))` to some `w ∈ π(Y)`, and `w`
has an edge into `α(X)`. In diagram terms: every box of `π^S(c_Y)` feeds an output wire `w` of
`π^S(c_Y)` that a box of `π^S(c_X)` reads. So no box of `π^S(c_Y)` is cut off when `π^S(c_Y)` is
plugged into `π^S(c_X)`. -/
def IsBoxFull : Prop :=
  ∀ X, ¬ H.IsInput X → ∀ Y ∈ H.parentSet X, ¬ H.IsInput Y → ∀ v ∈ π.alpha Y,
    ∃ w ∈ π.cells {Y}, L.PathAvoiding (π.cells (H.parentSet Y)) v w ∧
      ∃ z, L.Edge w z ∧ z ∈ π.alpha X

/-- A variable of the cell `π(X)` does not lie in the cell of the parents of `X`, since `X` is
not its own parent. -/
theorem not_mem_cells_parentSet {X : H.Var} {v : L.Var} (hv : v ∈ π.cells {X}) :
    v ∉ π.cells (H.parentSet X) := by
  rintro ⟨Y, hY, hvY⟩
  rw [mem_cellSet_singleton.1 hv] at hvY
  cases hvY
  by_cases hX : H.IsInput X
  · simp [CausalSignature.parentSet, H.parents_input X hX] at hY
  · exact H.not_mem_parentSet_self hX hY

/-- **Footnote 35.** `π(X) ⊆ α(X)`: a path of length zero does not pass through `π(Pa(X))`,
because `X` is not its own parent. -/
theorem cells_subset_alpha (X : H.Var) : π.cells {X} ⊆ π.alpha X :=
  fun v hv ↦ ⟨v, hv, ReflTransGen.refl, π.not_mem_cells_parentSet hv⟩

/-- Extra-simple implies simple. -/
theorem IsExtraSimple.isSimple {π : Partition L H} (h : π.IsExtraSimple) : π.IsSimple :=
  fun X Y hXY ↦ (h X Y hXY).mono_right (π.cells_subset_alpha Y)

/-- Strongly full implies full. -/
theorem IsStronglyFull.isFull {π : Partition L H} (h : π.IsStronglyFull) : π.IsFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨z, hvz, x, hx, hzx, -⟩ := h X hX Y hY hYin v hv
  exact ⟨x, hx, ReflTransGen.head hvz (hzx.lift id fun _ _ h ↦ h.2)⟩

/-- Strongly full implies box-full: every `v ∈ α(Y)` reaches some `w ∈ π(Y)`, and strong fullness
gives `w` an edge into `α(X)`. -/
theorem IsStronglyFull.isBoxFull {π : Partition L H} (h : π.IsStronglyFull) : π.IsBoxFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨w, hw, hp⟩ := hv
  exact ⟨w, hw, hp, h X hX Y hY hYin w hw⟩

/-- Box-full implies full: a variable of `π(Y)` lies in `α(Y)`, so it has a path through some
`w ∈ π(Y)` and an edge into `α(X)`, and from there a path into `π(X)`. -/
theorem IsBoxFull.isFull {π : Partition L H} (h : π.IsBoxFull) : π.IsFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨w, -, hvw, z, hwz, x, hx, hzx⟩ := h X hX Y hY hYin v (π.cells_subset_alpha Y hv)
  exact ⟨x, hx, hvw.reflTransGen.trans (ReflTransGen.head hwz hzx.reflTransGen)⟩

/-- The cell of the parents of `X` lies in the cell of the inputs and of the non-input
parents of `X`. -/
theorem cells_parentSet_subset (X : H.Var) :
    π.cells (H.parentSet X) ⊆ π.cells (H.inputSet ∪ (H.parentSet X \ H.inputSet)) := by
  rintro u ⟨Z, hZ, huZ⟩
  refine ⟨Z, ?_, huZ⟩
  by_cases hZin : H.IsInput Z
  · exact Or.inl hZin
  · exact Or.inr ⟨hZ, hZin⟩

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

/-- **Remark 56, necessity, for any box map.** If the box `c_X` of a non-input `X` has any image
`π(Pa(X)) → π(X)` at all, then `α(X)` contains no low-level input. -/
theorem not_input_of_mem_alpha (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell)
    {X : H.Var} (hX : ¬ H.IsInput X) {v : L.Var} (hv : v ∈ π.alpha X) : ¬ L.IsInput v :=
  fun hin ↦ (Diagram.isEmpty_of_input_reaches hin hv).false (F X hX)

/-- For an input `X`, `α(X) ⊆ π(X)`: no edge enters a low-level input, so a path into the cell of
an input has length zero. -/
theorem alpha_subset_of_input {X : H.Var} (hX : H.IsInput X) : π.alpha X ⊆ π.cells {X} := by
  rintro v ⟨x, hx, hp, -⟩
  rcases hp.cases_tail with rfl | ⟨c, -, -, hcx⟩
  · exact hx
  · have hxin : L.IsInput x := (π.input_iff x).2 ⟨X, hX, mem_cellSet_singleton.1 hx⟩
    exact absurd hcx (L.not_edge_input hxin)

/-- **Every output of a box image comes from a box.** An output wire `v ∈ π(X)` of any diagram
`π(Pa(X)) → π(X)` is not one of its input wires, since the cells of `X` and of its parents are
disjoint. -/
theorem exists_out_eq_inr (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell)
    {X : H.Var} (hX : ¬ H.IsInput X) (v : π.cells {X}) : ∃ k, (F X hX).out v = Sum.inr k := by
  cases hc : (F X hX).out v with
  | inr k => exact ⟨k, rfl⟩
  | inl a =>
    have hav := (F X hX).srcVar_out v
    rw [hc, Diagram.srcVar_inl] at hav
    exact absurd (hav ▸ a.property) (π.not_mem_cells_parentSet v.property)

/-- **The sets `α` of an input and of another variable are disjoint**, as soon as the box images
exist. If both are inputs, their cells are disjoint. If only `X` is an input, `α(X)` lies in
its cell, which consists of low-level inputs, and `α(Y)` contains no input (Remark 56). -/
theorem disjoint_alpha_of_isInput (F : BoxMap L.toCausalSignature H.toCausalSignature π.cell)
    {X Y : H.Var} (hXY : X ≠ Y) (hin : H.IsInput X ∨ H.IsInput Y) :
    Disjoint (π.alpha X) (π.alpha Y) := by
  wlog hX : H.IsInput X generalizing X Y
  · exact (this hXY.symm hin.symm (hin.resolve_left hX)).symm
  rw [Set.disjoint_left]
  intro v hvX hvY
  have hv := mem_cellSet_singleton.1 (alpha_subset_of_input hX hvX)
  by_cases hY : H.IsInput Y
  · have hv' := mem_cellSet_singleton.1 (alpha_subset_of_input hY hvY)
    exact hXY (Option.some_injective _ (hv.symm.trans hv'))
  · exact not_input_of_mem_alpha F hY hvY ((π.input_iff v).2 ⟨X, hX, hv⟩)

/-! ## Criteria for Definition 49 -/

/-- If every low-level edge into the cell of a non-input `X` comes from `π(Pa(X))`, then `α(X)`
is just the cell `π(X)`. -/
theorem alpha_subset_cells_of_parents {X : H.Var}
    (h : ∀ v ∈ π.cells {X}, ∀ w, L.Edge w v → w ∈ π.cells (H.parentSet X)) :
    π.alpha X ⊆ π.cells {X} := by
  rintro z ⟨x, hx, hp, -⟩
  rcases hp.cases_tail with rfl | ⟨c, -, hcA, hcx⟩
  · exact hx
  · exact absurd (h x hx c hcx) hcA

/-- **A criterion for extra-simplicity.** If every low-level edge into the cell of each non-input
`X` comes from `π(Pa(X))`, then every `α(X)` is the cell `π(X)`, and `π` is extra-simple. -/
theorem isExtraSimple_of_parents
    (h : ∀ X, ¬ H.IsInput X → ∀ v ∈ π.cells {X}, ∀ w, L.Edge w v → w ∈ π.cells (H.parentSet X)) :
    π.IsExtraSimple := by
  have key : ∀ Z, π.alpha Z ⊆ π.cells {Z} := fun Z ↦ by
    by_cases hZ : H.IsInput Z
    · exact alpha_subset_of_input hZ
    · exact alpha_subset_cells_of_parents (h Z hZ)
  intro X Y hXY
  refine Set.disjoint_left.2 fun v hX hY ↦ hXY ?_
  exact Option.some_injective _
    ((mem_cellSet_singleton.1 (key X hX)).symm.trans (mem_cellSet_singleton.1 (key Y hY)))

/-- **A criterion for strong fullness.** If each low-level variable in the cell of a non-input
parent `Y` of a non-input `X` has an edge into `π(X)`, then `π` is strongly full. -/
theorem isStronglyFull_of_edges
    (h : ∀ X, ¬ H.IsInput X → ∀ Y ∈ H.parentSet X, ¬ H.IsInput Y → ∀ v ∈ π.cells {Y},
      ∃ z ∈ π.cells {X}, L.Edge v z) : π.IsStronglyFull := by
  intro X hX Y hY hYin v hv
  obtain ⟨z, hz, hvz⟩ := h X hX Y hY hYin v hv
  exact ⟨z, hvz, π.cells_subset_alpha X hz⟩

end Partition

end CompositionalAbstraction.Free
