import LeanInterp.CompositionalAbstraction.Free.MechanismCD
import Mathlib.Tactic.DeriveFintype

/-!
# Fullness does not suffice in `CD(S)` (a counterexample to Proposition 67)

Proposition 67 of Lorenz and Tull claims that, in the free cd-category `CD(S)`, Equation (52)
holds for every Do-query as soon as the partition is extra-simple and full. This file shows that
the claim fails, and checks the corrected statement on a nearby example.

## The models

The high-level signature has an input `I` and non-inputs `X`, `Z`, `X'`, with

  `Pa(X) = {I}`, `Pa(Z) = {X}`, `Pa(X') = {X, Z}`.

The low-level signature has an input `i` and non-inputs `w`, `z`, `x'`, with

  `Pa(w) = {i}`, `Pa(z) = {w}`, `Pa(x') = {z}`.

The partition is `I ↦ {i}`, `X ↦ {w}`, `Z ↦ {z}`, `X' ↦ {x'}`.

The partition is extra-simple, since each `α` is just the cell. It is full: `w` reaches `x'`
through `z`. But the box image `π^S(c_X') : {w, z} → {x'}` must discard `w`, since `x'` reads
only `z`. In the query `(X' | V_in, Do(Z))` the diagram `|Q|_H` contains `c_X` and `c_X'`, so
`π^S(|Q|_H)` contains a box `c_w` whose output is discarded, while `|π(Q)|_L` has the single box
`c_x'`. In `CD(S)` a discarded box cannot be deleted, so the two diagrams differ.

When `x'` also reads `w` (the **strong** variant, `Pa(x') = {w, z}`), the partition is strongly
full and Equation (52) holds in `CD(S)` (`Partition.square_cd_of`).

## Main declarations

* `high`, `low`, `part`, `boxes`: the signatures, the partition, and the box images.
* `part_isExtraSimple`, `part_isFull`: the hypotheses of the paper's claim hold.
* `not_squareCD`: Equation (52) fails in `CD(S)`.
* `squareMarkov`: it holds in `Markov(S)`, as Proposition 67 says.
* `part_isStronglyFull`, `squareCD_strong`: in the strong variant our corrected condition holds,
  and so does Equation (52) in `CD(S)`.
-/

namespace CompositionalAbstraction.Free.Examples.FullNotEnough

open Relation

/-- The high-level variables. -/
inductive HV
  /-- The input `I`. -/
  | i
  /-- The variable `X`, computed from `I`. -/
  | x
  /-- The variable `Z`, computed from `X`. -/
  | z
  /-- The variable `X'`, computed from `X` and `Z`. -/
  | x'
  deriving DecidableEq, Fintype

/-- The low-level variables. -/
inductive LV
  /-- The input `i`. -/
  | i
  /-- The variable `w`, computed from `i`. -/
  | w
  /-- The variable `z`, computed from `w`. -/
  | z
  /-- The variable `x'`, computed from `z` (and from `w` in the strong variant). -/
  | x'
  deriving DecidableEq, Fintype

/-- The high-level parents. -/
def HV.parents : HV → List HV
  | .i => []
  | .x => [.i]
  | .z => [.x]
  | .x' => [.x, .z]

/-- An evaluation order of the high-level variables. -/
def HV.rank : HV → ℕ
  | .i => 0
  | .x => 1
  | .z => 2
  | .x' => 3

/-- The low-level parents. In the strong variant `x'` also reads `w`. -/
def LV.parents (strong : Bool) : LV → List LV
  | .i => []
  | .w => [.i]
  | .z => [.w]
  | .x' => if strong then [.w, .z] else [.z]

/-- An evaluation order of the low-level variables. -/
def LV.rank : LV → ℕ
  | .i => 0
  | .w => 1
  | .z => 2
  | .x' => 3

/-- The high-level causal signature: `I` is the only input. -/
abbrev highSig : CausalSignature := ⟨HV, HV.parents, fun V ↦ V = .i⟩

/-- The low-level causal signature: `i` is the only input. -/
abbrev lowSig (strong : Bool) : CausalSignature := ⟨LV, LV.parents strong, fun V ↦ V = .i⟩

/-- The high-level signature, with every variable an output. -/
abbrev high : OpenSignature where
  toCausalSignature := highSig
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) HV.rank) ?_ (InvImage.wf _ wellFounded_lt)
    rintro Y X ⟨h, -⟩
    cases X <;> cases Y <;> simp_all [HV.parents, HV.rank, InvImage]
  parents_input := by rintro V rfl; rfl
  IsOutput _ := True

/-- The low-level signature, with every variable an output. -/
abbrev low (strong : Bool) : OpenSignature where
  toCausalSignature := lowSig strong
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) LV.rank) ?_ (InvImage.wf _ wellFounded_lt)
    rintro Y X ⟨h, -⟩
    cases strong <;> cases X <;> cases Y <;> simp_all [LV.parents, LV.rank, InvImage]
  parents_input := by rintro V rfl; rfl
  IsOutput _ := True

/-- The owner of each low-level variable. -/
def cell : LV → Option HV
  | .i => some .i
  | .w => some .x
  | .z => some .z
  | .x' => some .x'

/-- The partition `I ↦ {i}`, `X ↦ {w}`, `Z ↦ {z}`, `X' ↦ {x'}`. -/
def part (strong : Bool) : Partition (low strong) high where
  cell := cell
  input_iff v := by cases v <;> simp [cell, high]
  output_of _ _ _ _ := trivial

/-! ## The low-level graph -/

/-- The edges of the low-level graph. -/
theorem low_edge_iff {s : Bool} {V W : LV} : (lowSig s).Edge V W ↔
    (V = .i ∧ W = .w) ∨ (V = .w ∧ W = .z) ∨ (V = .z ∧ W = .x') ∨ (s ∧ V = .w ∧ W = .x') := by
  cases s <;> cases V <;> cases W <;> simp [CausalSignature.Edge, LV.parents]

variable {s : Bool} {A B : Set LV}

/-- `x'` has no outgoing edge. -/
theorem reach_x' : (lowSig s).ReachesAvoiding A B .x' ↔ LV.x' ∉ A ∧ LV.x' ∈ B := by
  rw [CausalSignature.reachesAvoiding_iff]
  simp [low_edge_iff]

/-- `z` only has an edge into `x'`. -/
theorem reach_z : (lowSig s).ReachesAvoiding A B .z ↔
    LV.z ∉ A ∧ (LV.z ∈ B ∨ (lowSig s).ReachesAvoiding A B .x') := by
  rw [CausalSignature.reachesAvoiding_iff]
  simp [low_edge_iff]

/-- `w` has an edge into `z`, and into `x'` in the strong variant. -/
theorem reach_w : (lowSig s).ReachesAvoiding A B .w ↔ LV.w ∉ A ∧ (LV.w ∈ B ∨
    (lowSig s).ReachesAvoiding A B .z ∨ (s ∧ (lowSig s).ReachesAvoiding A B .x')) := by
  rw [CausalSignature.reachesAvoiding_iff]
  constructor
  · rintro ⟨hA, hB | ⟨W, hE, hW⟩⟩
    · exact ⟨hA, Or.inl hB⟩
    · rw [low_edge_iff] at hE
      rcases hE with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨hs, -, rfl⟩
      · cases h
      · exact ⟨hA, Or.inr (Or.inl hW)⟩
      · cases h
      · exact ⟨hA, Or.inr (Or.inr ⟨hs, hW⟩)⟩
  · rintro ⟨hA, hB | hz | ⟨hs, hx⟩⟩
    · exact ⟨hA, Or.inl hB⟩
    · exact ⟨hA, Or.inr ⟨.z, low_edge_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hz⟩⟩
    · exact ⟨hA, Or.inr ⟨.x', low_edge_iff.2 (Or.inr (Or.inr (Or.inr ⟨hs, rfl, rfl⟩))), hx⟩⟩

/-- `i` only has an edge into `w`. -/
theorem reach_i : (lowSig s).ReachesAvoiding A B .i ↔
    LV.i ∉ A ∧ (LV.i ∈ B ∨ (lowSig s).ReachesAvoiding A B .w) := by
  rw [CausalSignature.reachesAvoiding_iff]
  simp [low_edge_iff]

/-! ## The box images -/

/-- The low-level input `i` does not reach `π(X)` while avoiding `π(Pa(X))`, for a non-input `X`. -/
theorem not_reach_input (X : HV) (hX : ¬ high.IsInput X) :
    ¬ (lowSig s).ReachesAvoiding ((part s).cells (high.parentSet X)) ((part s).cells {X}) .i := by
  cases X
  · exact absurd rfl hX
  all_goals simp [reach_i, reach_w, Partition.cells, cellSet, part, cell,
    CausalSignature.parentSet, high, HV.parents]

/-- The box images: each `π^S(c_X)` is the normalised network diagram `π(Pa(X)) → π(X)`. -/
noncomputable def boxes (s : Bool) : BoxMap (low s).toCausalSignature high.toCausalSignature
    (part s).cell := fun X hX ↦
  Diagram.net (low s).acyclic fun V hV hin ↦ by
    have : V = .i := hin
    subst this
    exact not_reach_input X hX hV

/-- The box images are normalised network diagrams. -/
theorem boxes_isNormalisedNetworkMap : (part s).IsNormalisedNetworkMap (boxes s) :=
  fun _ _ ↦ ⟨Diagram.net_isNetwork _ _, Diagram.net_isNormalised _ _⟩

/-- Every high-level non-input is an output. -/
theorem high_out : ∀ X, ¬ high.IsInput X → high.IsOutput X := fun _ _ ↦ trivial

/-! ## The partition is extra-simple and full -/

/-- Each `α(X)` is just the cell `π(X)`. -/
theorem alpha_subset (X : HV) : (part s).alpha X ⊆ (part s).cells {X} := by
  intro v hv
  cases X
  · exact Partition.alpha_subset_of_input rfl hv
  all_goals cases v <;> simp_all [Partition.alpha, reach_i, reach_w, reach_z, reach_x',
    Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]

/-- **The partition is extra-simple**: different high-level variables have disjoint cells, and
each `α(X)` is the cell of `X`. -/
theorem part_isExtraSimple : (part s).IsExtraSimple := by
  intro X Y hXY
  refine Set.disjoint_left.2 fun v hX hY ↦ hXY ?_
  have h1 := mem_cellSet_singleton.1 (alpha_subset X hX)
  have h2 := mem_cellSet_singleton.1 (alpha_subset Y hY)
  exact Option.some_injective _ (h1.symm.trans h2)

/-- **The partition is full**: `w` reaches `z` and `x'`, and `z` reaches `x'`. -/
theorem part_isFull : (part s).IsFull := by
  intro X hX Y hY hYin v hv
  have hv' := mem_cellSet_singleton.1 hv
  have e1 : (low s).Edge .w .z := low_edge_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have e2 : (low s).Edge .z .x' := low_edge_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  cases X <;> cases Y <;> cases v <;> first
    | exact ⟨.z, mem_cellSet_singleton.2 rfl, ReflTransGen.single e1⟩
    | exact ⟨.x', mem_cellSet_singleton.2 rfl, (ReflTransGen.single e1).tail e2⟩
    | exact ⟨.x', mem_cellSet_singleton.2 rfl, ReflTransGen.single e2⟩
    | simp_all [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]

/-! ## Equation (52) fails in `CD(S)` -/

/-- The query `(X' | V_in, Do(Z))` is a Do-query. -/
theorem query : Partition.IsDoQuery (H := high) {HV.z} {HV.x'} :=
  ⟨by rintro _ rfl; simp, fun _ _ ↦ trivial⟩

/-- `X'` is a box of `|Q|_H`. -/
theorem x'_notMem : HV.x' ∉ high.inputSet ∪ {HV.z} := by
  simp [OpenSignature.inputSet, high]

/-- The only box of `|π(Q)|_L` is `c_x'`: `w` reaches `x'` only through `z`, which is opened. -/
theorem lowDo_node_eq (n : ((part false).lowDo {HV.z} {HV.x'}).Node) : n.val = .x' := by
  obtain ⟨v, hv⟩ := n
  replace hv : (lowSig false).ReachesAvoiding _ _ v := hv
  cases v <;> simp_all [reach_i, reach_w, reach_z, reach_x', Partition.cells, cellSet, part, cell,
    OpenSignature.inputSet, high, low]

/-- **Equation (52) fails in `CD(S)`.** The query `(X' | V_in, Do(Z))` has `π^S(|Q|_H)` with two
boxes, `c_x'` and the discarded `c_w`, while `|π(Q)|_L` has one. So the paper's claim that an
extra-simple and full partition satisfies Equation (52) in `CD(S)` is false. -/
theorem not_squareCD : ¬ (part false).SquareCD (boxes false) := by
  intro h
  obtain ⟨i⟩ := h {HV.z} {HV.x'} query
  let nX' : (high.doDiagram {HV.z} {HV.x'}).Node := Partition.doNode x'_notMem rfl
  obtain ⟨m, hm, -⟩ := high.doDiagram_arg nX' (Y := HV.x) (by simp [high, HV.parents, nX'])
    (by simp [OpenSignature.inputSet, high])
  have hw : (lowSig false).ReachesAvoiding ((part false).cells (high.parentSet m.val))
      ((part false).cells {m.val}) .w := by
    rw [hm, reach_w]
    simp [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]
  have hx' : (lowSig false).ReachesAvoiding ((part false).cells (high.parentSet HV.x'))
      ((part false).cells {HV.x'}) .x' := by
    rw [reach_x']
    simp [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]
  let p₁ : ((high.doDiagram {HV.z} {HV.x'}).subst (boxes false)).Node := ⟨nX', ⟨.x', hx'⟩⟩
  let p₂ : ((high.doDiagram {HV.z} {HV.x'}).subst (boxes false)).Node := ⟨m, ⟨.w, hw⟩⟩
  have hne : p₁ ≠ p₂ := by
    intro h'
    have := congrArg (fun p : ((high.doDiagram {HV.z} {HV.x'}).subst (boxes false)).Node ↦
      p.1.val) h'
    simp only [p₁, p₂, nX'] at this
    rw [hm] at this
    cases this
  apply hne
  apply i.equiv.injective
  exact Subtype.ext ((lowDo_node_eq _).trans (lowDo_node_eq _).symm)

/-- **Equation (52) holds in `Markov(S)`**, as Proposition 67 says, since the partition is
extra-simple. This is also a sanity check: the hypotheses of `square_markov_of_isExtraSimple`
hold here. -/
theorem squareMarkov : (part s).SquareMarkov (boxes s) :=
  Partition.square_markov_of_isExtraSimple boxes_isNormalisedNetworkMap part_isExtraSimple

/-- Equation (52) holds in `Cart(S)` as well. -/
theorem squareCart : (part s).SquareCart (boxes s) :=
  Partition.square_cart_of_isSimple boxes_isNormalisedNetworkMap part_isExtraSimple.isSimple

/-! ## The strong variant -/

/-- **In the strong variant the partition is strongly full**: `w` has edges into `z` and `x'`,
and `z` into `x'`. -/
theorem part_isStronglyFull : (part true).IsStronglyFull := by
  intro X hX Y hY hYin v hv
  have hv' := mem_cellSet_singleton.1 hv
  have hz : LV.z ∈ (part true).alpha .z := by
    rw [Partition.alpha, Set.mem_ofPred_eq, reach_z]
    simp [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]
  have hx' : LV.x' ∈ (part true).alpha .x' := by
    rw [Partition.alpha, Set.mem_ofPred_eq, reach_x']
    simp [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]
  cases X <;> cases Y <;> cases v <;> first
    | exact ⟨.z, low_edge_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hz⟩
    | exact ⟨.x', low_edge_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))), hx'⟩
    | exact ⟨.x', low_edge_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hx'⟩
    | simp_all [Partition.cells, cellSet, part, cell, CausalSignature.parentSet, high, HV.parents]

/-- **Equation (52) holds in `CD(S)` for the strong variant**, by the corrected Proposition 67.
This is the sanity check for `square_cd_of`: its hypotheses hold in a model with a real
intermediate box. -/
theorem squareCD_strong : (part true).SquareCD (boxes true) :=
  Partition.square_cd_of boxes_isNormalisedNetworkMap part_isExtraSimple part_isStronglyFull


/-! ## Sanity checks for the necessity theorems of Proposition 67 -/

/-- **The necessity halves of Proposition 67 apply to the strong variant**: its box images are
normalised network diagrams, every high-level non-input is an output, and Equation (52) holds in
all three structure categories, so the theorems give simple, extra-simple and full. -/
theorem necessity_sanity :
    (part true).IsSimple ∧ (part true).IsExtraSimple ∧ (part true).IsFull :=
  ⟨Partition.isSimple_of_square_cart boxes_isNormalisedNetworkMap high_out squareCart,
    Partition.isExtraSimple_of_square_cd boxes_isNormalisedNetworkMap high_out squareCD_strong,
    Partition.isFull_of_square_cd high_out squareCD_strong⟩

/-- The `Markov(S)` necessity theorem applies as well. -/
theorem markov_necessity_sanity : (part s).IsExtraSimple :=
  Partition.isExtraSimple_of_square_markov boxes_isNormalisedNetworkMap high_out squareMarkov

end CompositionalAbstraction.Free.Examples.FullNotEnough
