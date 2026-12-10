import LeanInterp.CompositionalAbstraction.Free.Theorem51
import Mathlib.Tactic.DeriveFintype

/-!
# Fullness does not suffice in `CD(S)` (counterexamples to Proposition 67 and Theorem 51)

Proposition 67 of Lorenz and Tull claims that, in the free cd-category `CD(S)`, Equation (52)
holds for every Do-query as soon as the partition is extra-simple and full. Theorem 51 builds on
it: a constructive abstraction whose partition is extra-simple and full should be mechanism-level
in `CD(S)`. This file shows that both claims fail, and checks the corrected statements on a nearby
example.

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

For Theorem 51 we add models in `Type`: `X = f(I)`, `Z = g(X)`, `X' = h(Z)` at the high level,
where the mechanism of `X'` ignores its parent `X`, and `w = f(i)`, `z = g(w)`, `x' = h(z)` at the
low level, with `τ` the identity on each one-variable cell. This is a constructive abstraction,
and it meets every hypothesis of Theorem 51. But Equation (52) fails in `CD(S)` for every choice
of box images, so the abstraction is not mechanism-level in `CD(S)`.

When `x'` also reads `w` (the **strong** variant, `Pa(x') = {w, z}`), the partition is strongly
full and Equation (52) holds in `CD(S)` (`Partition.square_cd_of`).

## Main declarations

* `high`, `low`, `part`, `boxes`: the signatures, the partition, and the box images.
* `part_isExtraSimple`, `part_isFull`: the hypotheses of the paper's claim hold.
* `not_squareCD_any`, `not_squareCD`: Equation (52) fails in `CD(S)`, for any box images.
* `not_part_isBoxFull`: the partition is not box-full, as the corrected Proposition 67 predicts.
* `squareMarkov`: Equation (52) holds in `Markov(S)`, as Proposition 67 says.
* `isConstructive`, `not_theorem51_cd`: Theorem 51 (2) ⇒ (1) fails in `CD(S)`.
* `mechanismLevel_markov`: the same abstraction is mechanism-level in `Markov(S)`.
* `part_isStronglyFull`, `part_isBoxFull`, `squareCD_strong`: in the strong variant our corrected
  conditions hold, and so does Equation (52) in `CD(S)`.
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
each `α(X)` lies in the cell of `X`. -/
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

/-- **Equation (52) fails in `CD(S)`, for every choice of box images.** In the query
`(X' | V_in, Do(Z))`, the diagram `π^S(|Q|_H)` has a box producing `x'` inside `π^S(c_X')` and a
box producing `w` inside `π^S(c_X)`, whatever the box images are. But `|π(Q)|_L` has only one
box, `c_x'`. So no functor `π^S` makes the square commute in `CD(S)`. -/
theorem not_squareCD_any
    (F : BoxMap (low false).toCausalSignature high.toCausalSignature (part false).cell) :
    ¬ (part false).SquareCD F := by
  intro h
  obtain ⟨i⟩ := h {HV.z} {HV.x'} query
  let D := high.doDiagram {HV.z} {HV.x'}
  let nX' : D.Node := Partition.doNode x'_notMem rfl
  obtain ⟨m, hm, -⟩ := high.doDiagram_arg nX' (Y := HV.x) (by simp [high, HV.parents, nX'])
    (by simp [OpenSignature.inputSet, high])
  have hmx : D.label m = HV.x := hm
  obtain ⟨k₁, -⟩ := (part false).exists_out_eq_inr F (D.label_box nX')
    ⟨LV.x', mem_cellSet_singleton.2 rfl⟩
  obtain ⟨k₂, -⟩ := (part false).exists_out_eq_inr F (D.label_box m)
    ⟨LV.w, mem_cellSet_singleton.2 (by rw [hmx]; rfl)⟩
  have hne : (⟨nX', k₁⟩ : (D.subst F).Node) ≠ ⟨m, k₂⟩ := by
    intro h'
    have hval : HV.x' = m.val := congrArg (fun p : (D.subst F).Node ↦ p.1.val) h'
    exact absurd (hval.trans hm) (by decide)
  exact hne (i.equiv.injective (Subtype.ext ((lowDo_node_eq _).trans (lowDo_node_eq _).symm)))

/-- **Equation (52) fails in `CD(S)`** for the box images `boxes`. So the paper's claim that an
extra-simple and full partition satisfies Equation (52) in `CD(S)` is false. -/
theorem not_squareCD : ¬ (part false).SquareCD (boxes false) :=
  not_squareCD_any (boxes false)

/-- **The partition is not box-full.** The reason is that `w ∈ π(X)` has no edge into `α(X')`.
We prove it from the corrected Proposition 67: a box-full partition would satisfy Equation (52),
which `not_squareCD` refutes. -/
theorem not_part_isBoxFull : ¬ (part false).IsBoxFull := fun h ↦
  not_squareCD (Partition.square_cd_of_isBoxFull boxes_isNormalisedNetworkMap part_isExtraSimple h)

/-- **Equation (52) holds in `Markov(S)`**, as Proposition 67 says, since the partition is
extra-simple. -/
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
This checks that the hypotheses of `square_cd_of` can be met. -/
theorem squareCD_strong : (part true).SquareCD (boxes true) :=
  Partition.square_cd_of boxes_isNormalisedNetworkMap part_isExtraSimple part_isStronglyFull

/-- **The strong variant is box-full**, so it also meets the exact condition of the corrected
Proposition 67 (`Partition.square_cd_iff`). -/
theorem part_isBoxFull : (part true).IsBoxFull :=
  part_isStronglyFull.isBoxFull

/-! ## Sanity checks for the necessity theorems of Proposition 67 -/

/-- **The necessity halves of Proposition 67 apply to the strong variant**: every high-level
non-input is an output, and Equation (52) holds in all three structure categories, so the
theorems give simple, extra-simple, full and box-full. -/
theorem necessity_sanity : (part true).IsSimple ∧ (part true).IsExtraSimple ∧
    (part true).IsFull ∧ (part true).IsBoxFull :=
  ⟨Partition.isSimple_of_square_cart high_out squareCart,
    Partition.isExtraSimple_of_square_cd high_out squareCD_strong,
    Partition.isFull_of_square_cd high_out squareCD_strong,
    Partition.isBoxFull_of_square_cd high_out squareCD_strong⟩

/-- The `Markov(S)` necessity theorem applies as well. -/
theorem markov_necessity_sanity : (part s).IsExtraSimple :=
  Partition.isExtraSimple_of_square_markov high_out squareMarkov

/-- **The derivation of the box images applies**: Equation (52) in `CD(S)` for the strong
variant, and in `Markov(S)` for both variants, gives box images that are normalised network
diagrams, as Proposition 67 derives. -/
theorem boxes_sanity : (part true).IsNormalisedNetworkMap (boxes true) ∧
    (part s).IsPrunedNetworkMap (boxes s) :=
  ⟨Partition.isNormalisedNetworkMap_of_square_cd high_out squareCD_strong,
    Partition.isPrunedNetworkMap_of_square_markov high_out squareMarkov⟩

/-! ## Theorem 51 fails in `CD(S)` -/

section Models

variable (f g h : ℕ → ℕ)

/-- The low-level mechanisms of the original variant: `w = f(i)`, `z = g(w)`, `x' = h(z)`. -/
def lowMech : ∀ V : LV, ¬ V = .i → (∀ _ : Fin (LV.parents false V).length, ℕ) → ℕ
  | .w, _, p => f (p ⟨0, by simp [LV.parents]⟩)
  | .z, _, p => g (p ⟨0, by simp [LV.parents]⟩)
  | .x', _, p => h (p ⟨0, by simp [LV.parents]⟩)
  | .i, hi, _ => absurd rfl hi

/-- The low-level model in `Type`, with values in `ℕ`. -/
abbrev ML : FreeCart.TypeModel (low false).toCausalSignature where
  Val _ := ℕ
  mech := lowMech f g h

/-- The high-level mechanisms: `X = f(I)`, `Z = g(X)`, and `X' = h(Z)`. The mechanism of `X'`
has both parents `X` and `Z` as inputs, as the signature requires, but ignores `X`. A causal
model may do so: Definition 10 asks only for a channel `Pa(X') → X'`. -/
def highMech : ∀ V : HV, ¬ V = .i → (∀ _ : Fin (HV.parents V).length, ℕ) → ℕ
  | .x, _, p => f (p ⟨0, by simp [HV.parents]⟩)
  | .z, _, p => g (p ⟨0, by simp [HV.parents]⟩)
  | .x', _, p => h (p ⟨1, by simp [HV.parents]⟩)
  | .i, hi, _ => absurd rfl hi

/-- The high-level model in `Type`, with values in `ℕ`. -/
abbrev MH : FreeCart.TypeModel high.toCausalSignature where
  Val _ := ℕ
  mech := highMech f g h

end Models

/-- The low-level variable in the cell of each high-level variable. -/
def lowOf : HV → LV
  | .i => .i
  | .x => .w
  | .z => .z
  | .x' => .x'

/-- Each high-level variable owns the low-level variable `lowOf X`. -/
theorem mem_cells_lowOf (X : HV) : lowOf X ∈ (part false).cells {X} := by
  cases X <;> exact mem_cellSet_singleton.2 rfl

variable {f g h : ℕ → ℕ}

/-- The map `τ`: each cell has one variable, and `τ` reads it. -/
def τ : Partition.TauMap (part false) (ML f g h) (MH f g h) :=
  fun X u ↦ u ⟨lowOf X, mem_cells_lowOf X⟩

/-- **Each component of `τ` is surjective**, as Definition 19 asks of an abstraction. -/
theorem tau_surjective (X : HV) : Function.Surjective (τ (f := f) (g := g) (h := h) X) :=
  fun n ↦ ⟨fun _ ↦ n, rfl⟩

/-- A low-level variable `lowOf X` lies in the cell of `T` only if `X ∈ T`. -/
theorem lowOf_mem_cells {X : HV} {T : Set HV} (h : lowOf X ∈ (part false).cells T) : X ∈ T := by
  obtain ⟨Y, hY, hXY⟩ := h
  cases X <;> cases Y <;> first | exact hY | cases hXY

/-- **The abstraction is constructive.** The two models compute the same values along the chain
`I → X → Z → X'`, and opening a high-level variable opens its cell. -/
theorem isConstructive : (part false).IsConstructive (τ (f := f) (g := g) (h := h)) := by
  intro T r hr X hX hXT
  have hcell : lowOf X ∉ (part false).cells T := fun hT ↦ hXT (lowOf_mem_cells hT)
  cases X with
  | i => exact absurd rfl hX
  | x => exact hr LV.w (by decide) hcell
  | z => exact hr LV.z (by decide) hcell
  | x' => exact hr LV.x' (by decide) hcell

/-- **Theorem 51 (2) ⇒ (1) fails in `CD(S)`.** Each component of `τ` is surjective, the
abstraction is constructive, every high-level non-input is an output, every low-level input has a
value, and the partition is extra-simple and full, so it is structurally well-behaved for `CD(S)`
(Definition 50). Yet no choice of box images makes it mechanism-level in `CD(S)`, since
Equation (52) fails for every box map. -/
theorem not_theorem51_cd :
    (∀ X, Function.Surjective (τ (f := f) (g := g) (h := h) X)) ∧
    (∀ X, ¬ high.IsInput X → high.IsOutput X) ∧
    (∀ v, (low false).IsInput v → Nonempty ((ML f g h).Val v)) ∧
    (part false).IsConstructive (τ (f := f) (g := g) (h := h)) ∧
    (part false).IsWellBehaved .cd ∧
    ¬ ∃ F, (part false).IsMechanismLevel .cd F (τ (f := f) (g := g) (h := h)) :=
  ⟨tau_surjective, high_out, fun _ _ ↦ ⟨0⟩, isConstructive, ⟨part_isExtraSimple, part_isFull⟩,
    fun ⟨F, hF⟩ ↦ not_squareCD_any F hF.1⟩

/-- In `Markov(S)`, where discarded boxes may be deleted, the same abstraction is mechanism-level,
as Theorem 51 says. -/
theorem mechanismLevel_markov :
    ∃ F, (part false).IsMechanismLevel .markov F (τ (f := f) (g := g) (h := h)) :=
  (Partition.theorem51 (ML := ML f g h) .markov (fun hk ↦ by cases hk) high_out
    (fun _ _ ↦ ⟨0⟩) _).2
    ⟨isConstructive, part_isExtraSimple⟩

end CompositionalAbstraction.Free.Examples.FullNotEnough
