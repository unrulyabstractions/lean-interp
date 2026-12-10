import LeanInterp.CompositionalAbstraction.Free.Partition
import LeanInterp.CompositionalAbstraction.Free.Pruning
import LeanInterp.CompositionalAbstraction.Free.Tree

/-!
# Mechanism-level abstraction: the diagram half (Section 6.2, Proposition 67)

A constructive abstraction `(π, τ)` is **mechanism-level** when each high-level mechanism `c_X`
is implemented by a low-level diagram `π^S(c_X)` (Equation (50)), so that opening the low-level
model at `π(S)` gives the same diagram as applying `π^S` to the high-level model opened at `S`
(Equation (52)):

  `|π(Q)|_L = π^S(|Q|_H)` for every Do-query `Q`.

This file studies that equation of diagrams in `Cart(S)` and `Markov(S)`. Whether it holds
depends on the structure category: in `Cart(S)` copies of a deterministic box may be merged, and
in `Markov(S)` discarded boxes may be deleted. Proposition 67 says that, for box images that are
normalised network diagrams, Equation (52) holds exactly when the partition `π` is

* **simple**, in `Cart(S)` (`square_cart_iff`);
* **extra-simple**, in `Markov(S)` (`square_markov_iff`).

The `CD(S)` case is in `Free/MechanismCD.lean`.

## Main declarations

* `Partition.IsDoQuery`, `SquareCart`, `SquareMarkov`, `SquareCD`: Equation (52) for all
  Do-queries, in each structure category.
* `Partition.square_cart_iff`, `Partition.square_markov_iff`: Proposition 67 for `Cart(S)` and
  `Markov(S)`.
* `Partition.exists_subst_node_of_alpha`, `Partition.isExtraSimple_of_no_two_copies`: the steps of
  the necessity proofs that the `CD(S)` case reuses.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace Partition

variable {L H : OpenSignature.{u}} (π : Partition L H)

/-! ## Equation (52) in the three structure categories -/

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

end Partition

end CompositionalAbstraction.Free
