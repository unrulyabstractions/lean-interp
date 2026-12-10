import LeanInterp.CompositionalAbstraction.Free.Theorem51
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# The petition example (Examples 27 and 53)

Example 27 of Lorenz and Tull (from Beckers and Halpern) abstracts a vote. At the low level, 99
voters `X_1, ..., X_99` each vote yes (`1`) or no (`0`), as a function `f_{X_i}` of two
advertisements `A_1`, `A_2` and their own background input `U_i`. The variable `T` counts the
yes votes. At the high level, the voters form three groups of 33. The variable `G_k` counts the
yes votes of group `k`, and `T'` says whether the petition passes, that is, whether more than 49
voters say yes.

The partition sends `G_k` to the voters of group `k`, `U_k'` to their background inputs, `T'` to
`T`, and each advertisement and its input to itself. The map `τ` sums the votes of a group, and
sends `T` to whether it exceeds 49.

We prove the claims of Example 27 and Example 53 for every choice of the functions `f_{X_i}`,
`f_{A_1}`, `f_{A_2}`:

* `petition_isConstructive`: `(π, τ)` is a constructive abstraction (Example 27).
* `part_isExtraSimple`: the partition is extra-simple, hence simple (Example 53).
* `mechanismLevel_cart`, `mechanismLevel_markov`: the abstraction is mechanism-level in
  `Cart(S)` and in `Markov(S)` (Example 53).
* `mechanismLevel_cd`: it is also mechanism-level in `CD(S)`, since the partition is strongly
  full.

These also check that the hypotheses of Theorem 51 (`Partition.theorem51`) and of its corrected
`CD(S)` case can be met by a real abstraction.

## Encoding

Every low-level variable takes values in `ℕ`; the votes `f_{X_i}` land in `Fin 2`. The paper says
`G_k` is valued in `[1, 33]`; a count of 33 binary votes lies in `[0, 33]`, so we take `ℕ`. The
high-level input `U_k'` of group `k` is the tuple of the background inputs of its voters.
-/

namespace CompositionalAbstraction.Free.Examples.Petition

open Relation

/-- The group of voter `i`: voters `0` to `32` form group `0`, and so on. -/
def group (i : Fin 99) : Fin 3 := ⟨i.val / 33, by omega⟩

/-- The low-level variables. -/
inductive LV
  /-- The background input `U_i` of voter `i`. -/
  | u (i : Fin 99)
  /-- The background input `U_100` of the first advertisement. -/
  | u100
  /-- The background input `U_101` of the second advertisement. -/
  | u101
  /-- The first advertisement `A_1`. -/
  | a1
  /-- The second advertisement `A_2`. -/
  | a2
  /-- The vote `X_i` of voter `i`. -/
  | x (i : Fin 99)
  /-- The number `T` of yes votes. -/
  | t
  deriving DecidableEq, Fintype

/-- The high-level variables. -/
inductive HV
  /-- The background input `U_k'` of group `k`. -/
  | u (k : Fin 3)
  /-- The background input `U_100` of the first advertisement. -/
  | u100
  /-- The background input `U_101` of the second advertisement. -/
  | u101
  /-- The first advertisement `A_1`. -/
  | a1
  /-- The second advertisement `A_2`. -/
  | a2
  /-- The number `G_k` of yes votes in group `k`. -/
  | g (k : Fin 3)
  /-- Whether the petition passes, `T'`. -/
  | t'
  deriving DecidableEq, Fintype

/-- The low-level parents. -/
def LV.parents : LV → List LV
  | .u _ | .u100 | .u101 => []
  | .a1 => [.u100]
  | .a2 => [.u101]
  | .x i => [.a1, .a2, .u i]
  | .t => List.ofFn LV.x

/-- The low-level inputs: the background inputs. -/
def LV.IsInput : LV → Prop
  | .u _ | .u100 | .u101 => True
  | _ => False

/-- An evaluation order of the low-level variables. -/
def LV.rank : LV → ℕ
  | .u _ | .u100 | .u101 => 0
  | .a1 | .a2 => 1
  | .x _ => 2
  | .t => 3

/-- Parents come earlier in the evaluation order. -/
theorem LV.rank_lt {Y X : LV} (h : Y ∈ LV.parents X) : Y.rank < X.rank := by
  cases X with
  | t =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    simp [LV.rank]
  | a1 | a2 =>
    simp only [LV.parents, List.mem_singleton] at h
    subst h
    simp [LV.rank]
  | x i =>
    simp only [LV.parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [LV.rank]
  | u _ | u100 | u101 => simp [LV.parents] at h

/-- The high-level parents. -/
def HV.parents : HV → List HV
  | .u _ | .u100 | .u101 => []
  | .a1 => [.u100]
  | .a2 => [.u101]
  | .g k => [.a1, .a2, .u k]
  | .t' => [.g 0, .g 1, .g 2]

/-- The high-level inputs: the background inputs. -/
def HV.IsInput : HV → Prop
  | .u _ | .u100 | .u101 => True
  | _ => False

/-- An evaluation order of the high-level variables. -/
def HV.rank : HV → ℕ
  | .u _ | .u100 | .u101 => 0
  | .a1 | .a2 => 1
  | .g _ => 2
  | .t' => 3

/-- Parents come earlier in the evaluation order. -/
theorem HV.rank_lt {Y X : HV} (h : Y ∈ HV.parents X) : Y.rank < X.rank := by
  cases X <;> simp only [HV.parents, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl <;> simp [HV.rank]

/-- The low-level causal signature. -/
abbrev lowSig : CausalSignature := ⟨LV, LV.parents, LV.IsInput⟩

/-- The high-level causal signature. -/
abbrev highSig : CausalSignature := ⟨HV, HV.parents, HV.IsInput⟩

/-- The low-level model's signature, with every variable an output. -/
abbrev low : OpenSignature where
  toCausalSignature := lowSig
  acyclic := Subrelation.wf (r := InvImage (· < ·) LV.rank) (fun h ↦ LV.rank_lt h.1)
    (InvImage.wf _ wellFounded_lt)
  parents_input V hV := by cases V <;> first | rfl | exact absurd hV id
  IsOutput _ := True

/-- The high-level model's signature, with every variable an output. -/
abbrev high : OpenSignature where
  toCausalSignature := highSig
  acyclic := Subrelation.wf (r := InvImage (· < ·) HV.rank) (fun h ↦ HV.rank_lt h.1)
    (InvImage.wf _ wellFounded_lt)
  parents_input V hV := by cases V <;> first | rfl | exact absurd hV id
  IsOutput _ := True

/-- The owner of each low-level variable. -/
def cell : LV → Option HV
  | .u i => some (.u (group i))
  | .u100 => some .u100
  | .u101 => some .u101
  | .a1 => some .a1
  | .a2 => some .a2
  | .x i => some (.g (group i))
  | .t => some .t'

/-- The partition of Example 27. -/
def part : Partition low high where
  cell := cell
  input_iff v := by
    cases v <;> simp [cell, LV.IsInput, HV.IsInput]
  output_of _ _ _ _ := trivial

/-! ## The models -/

section Models

variable (fX : Fin 99 → ℕ → ℕ → ℕ → Fin 2) (fA1 fA2 : ℕ → ℕ)

/-- The low-level mechanisms: each voter votes by `f_{X_i}`, and `T` counts the yes votes. -/
def lowMech : ∀ V : LV, ¬ LV.IsInput V → (∀ _ : Fin (LV.parents V).length, ℕ) → ℕ
  | .a1, _, p => fA1 (p ⟨0, by simp [LV.parents]⟩)
  | .a2, _, p => fA2 (p ⟨0, by simp [LV.parents]⟩)
  | .x i, _, p => fX i (p ⟨0, by simp [LV.parents]⟩) (p ⟨1, by simp [LV.parents]⟩)
      (p ⟨2, by simp [LV.parents]⟩)
  | .t, _, p => ∑ i : Fin 99, p ⟨i, by simp only [LV.parents, List.length_ofFn]; exact i.isLt⟩
  | .u _, h, _ | .u100, h, _ | .u101, h, _ => absurd trivial h

/-- The low-level model in `Type`: every variable takes values in `ℕ`. -/
abbrev ML : FreeCart.TypeModel lowSig where
  Val _ := ℕ
  mech := lowMech fX fA1 fA2

/-- The high-level values: tuples of background inputs for `U_k'`, a truth value for `T'`, and
`ℕ` otherwise. -/
abbrev HVal : HV → Type
  | .u k => {i : Fin 99 // group i = k} → ℕ
  | .t' => Bool
  | _ => ℕ

/-- The high-level mechanisms: `G_k` counts the yes votes of group `k`, and `T'` says whether
more than 49 voters say yes. -/
def highMech : ∀ V : HV, ¬ HV.IsInput V →
    (∀ j : Fin (HV.parents V).length, HVal (HV.parents V)[j]) → HVal V
  | .a1, _, p => fA1 (show ℕ from p ⟨0, by simp [HV.parents]⟩)
  | .a2, _, p => fA2 (show ℕ from p ⟨0, by simp [HV.parents]⟩)
  | .g k, _, p => ∑ i : {i : Fin 99 // group i = k},
      (fX i.val (show ℕ from p ⟨0, by simp [HV.parents]⟩) (show ℕ from p ⟨1, by simp [HV.parents]⟩)
        ((show {i : Fin 99 // group i = k} → ℕ from p ⟨2, by simp [HV.parents]⟩) i) : ℕ)
  | .t', _, p => decide (49 < (show ℕ from p ⟨0, by simp [HV.parents]⟩)
      + (show ℕ from p ⟨1, by simp [HV.parents]⟩) + (show ℕ from p ⟨2, by simp [HV.parents]⟩))
  | .u _, h, _ | .u100, h, _ | .u101, h, _ => absurd trivial h

/-- The high-level model in `Type`. -/
abbrev MH : FreeCart.TypeModel highSig where
  Val := HVal
  mech := highMech fX fA1 fA2

end Models

/-- A low-level variable lies in the cell of `X` when `cell` sends it to `X`. -/
theorem mem_cells_singleton {v : LV} {X : HV} (h : cell v = some X) :
    v ∈ part.cells {X} :=
  mem_cellSet_singleton.2 h

/-- The map `τ` of Example 27: identity on the advertisements and their inputs, tupling on the
voters' inputs, the sum of the votes of a group, and the threshold `T > 49`. -/
def tau : ∀ X : HV, (part.cells {X} → ℕ) → HVal X
  | .u k, v => fun i ↦ v ⟨.u i.val, mem_cells_singleton (by simp [cell, i.property])⟩
  | .u100, v => v ⟨.u100, mem_cells_singleton rfl⟩
  | .u101, v => v ⟨.u101, mem_cells_singleton rfl⟩
  | .a1, v => v ⟨.a1, mem_cells_singleton rfl⟩
  | .a2, v => v ⟨.a2, mem_cells_singleton rfl⟩
  | .g k, v => ∑ i : {i : Fin 99 // group i = k},
      v ⟨.x i.val, mem_cells_singleton (by simp [cell, i.property])⟩
  | .t', v => decide (49 < v ⟨.t, mem_cells_singleton rfl⟩)

variable {fX : Fin 99 → ℕ → ℕ → ℕ → Fin 2} {fA1 fA2 : ℕ → ℕ}

/-- The map `τ` as a family of components for the two models. -/
def τ : Partition.TauMap part (ML fX fA1 fA2) (MH fX fA1 fA2) := tau

/-- Summing over the voters is summing over the three groups. -/
theorem sum_groups (f : Fin 99 → ℕ) :
    ∑ i, f i = ∑ i : {i // group i = 0}, f i + ∑ i : {i // group i = 1}, f i
      + ∑ i : {i // group i = 2}, f i := by
  rw [← Fintype.sum_fiberwise group f, Fin.sum_univ_three]

/-- **Equation (51) holds on solutions.** Opening the low-level model at the cells of the parents
of `G_k`, each vote obeys its mechanism, so the group count is the high-level mechanism of `G_k`.
Opening it at the votes, `T` counts them, and the threshold of the count is `f_{T'}` of the group
counts. -/
theorem isLocallyNatural : part.IsLocallyNatural (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) := by
  intro X hX r hr
  cases X with
  | u k => exact absurd trivial hX
  | u100 => exact absurd trivial hX
  | u101 => exact absurd trivial hX
  | a1 =>
    exact hr .a1 (fun h ↦ h)
      (by simp [cellSet, part, cell, CausalSignature.parentSet, HV.parents])
  | a2 =>
    exact hr .a2 (fun h ↦ h)
      (by simp [cellSet, part, cell, CausalSignature.parentSet, HV.parents])
  | g k =>
    change ∑ i : {i : Fin 99 // group i = k}, r (.x i.val) = ∑ i : {i : Fin 99 // group i = k},
      (fX i.val (r .a1) (r .a2) (r (.u i.val)) : ℕ)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hr (.x i.val) (fun h ↦ h)
      (by simp [cellSet, part, cell, CausalSignature.parentSet, HV.parents])
    exact this
  | t' =>
    change decide (49 < r .t) = decide (49 < ∑ i : {i : Fin 99 // group i = 0}, r (.x i.val)
      + ∑ i : {i : Fin 99 // group i = 1}, r (.x i.val)
      + ∑ i : {i : Fin 99 // group i = 2}, r (.x i.val))
    have ht := hr .t (fun h ↦ h)
      (by simp [cellSet, part, cell, CausalSignature.parentSet, HV.parents])
    have ht' : r .t = ∑ i : Fin 99, r (.x i) := by
      rw [ht]
      simp only [ML, lowMech]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (List.ofFn LV.x)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = LV.x i :=
        List.getElem_ofFn _
      exact congrArg (fun v : LV ↦ (r v : ℕ)) hi
    rw [ht', sum_groups fun i ↦ r (.x i)]


/-! ## Example 53: the partition is extra-simple and strongly full -/

/-- Only `A_1` lies in the cell of `A_1`. -/
theorem eq_a1_of_cell {v : LV} (h : cell v = some .a1) : v = .a1 := by
  cases v <;> simp [cell] at h ⊢

/-- Only `A_2` lies in the cell of `A_2`. -/
theorem eq_a2_of_cell {v : LV} (h : cell v = some .a2) : v = .a2 := by
  cases v <;> simp [cell] at h ⊢

/-- The cell of `G_k` holds the votes of group `k`. -/
theorem exists_x_of_cell {v : LV} {k : Fin 3} (h : cell v = some (.g k)) :
    ∃ i, group i = k ∧ v = .x i := by
  cases v with
  | x i => exact ⟨i, HV.g.inj (Option.some_injective _ h), rfl⟩
  | _ => simp [cell] at h

/-- Every group has a voter: voter `33 k` lies in group `k`. -/
theorem exists_voter (k : Fin 3) : ∃ i, group i = k :=
  ⟨⟨33 * k.val, by omega⟩, Fin.ext (by simp [group])⟩

/-- **The partition is extra-simple** (Example 53): every low-level edge into a cell comes from the
cells of the high-level parents, so each `α(X)` is the cell `π(X)`. -/
theorem part_isExtraSimple : part.IsExtraSimple := by
  refine Partition.isExtraSimple_of_parents fun X _ v hv w hw ↦ ?_
  have hvX : cell v = some X := mem_cellSet_singleton.1 hv
  have hwv : w ∈ LV.parents v := hw.1
  cases v with
  | u i => simp [LV.parents] at hwv
  | u100 => simp [LV.parents] at hwv
  | u101 => simp [LV.parents] at hwv
  | a1 =>
    obtain rfl : X = .a1 := (Option.some_injective _ hvX).symm
    simp only [LV.parents, List.mem_singleton] at hwv
    subst hwv
    exact ⟨.u100, by simp [CausalSignature.parentSet, HV.parents], rfl⟩
  | a2 =>
    obtain rfl : X = .a2 := (Option.some_injective _ hvX).symm
    simp only [LV.parents, List.mem_singleton] at hwv
    subst hwv
    exact ⟨.u101, by simp [CausalSignature.parentSet, HV.parents], rfl⟩
  | x i =>
    obtain rfl : X = .g (group i) := (Option.some_injective _ hvX).symm
    simp only [LV.parents, List.mem_cons, List.not_mem_nil, or_false] at hwv
    rcases hwv with rfl | rfl | rfl
    · exact ⟨.a1, by simp [CausalSignature.parentSet, HV.parents], rfl⟩
    · exact ⟨.a2, by simp [CausalSignature.parentSet, HV.parents], rfl⟩
    · exact ⟨.u (group i), by simp [CausalSignature.parentSet, HV.parents], rfl⟩
  | t =>
    obtain rfl : X = .t' := (Option.some_injective _ hvX).symm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hwv
    refine ⟨.g (group j), ?_, rfl⟩
    generalize group j = k
    fin_cases k <;> simp [CausalSignature.parentSet, HV.parents]

/-- The partition is simple (Example 53). -/
theorem part_isSimple : part.IsSimple := part_isExtraSimple.isSimple

/-- **The partition is strongly full**: each advertisement feeds a voter of every group, and each
vote feeds `T`. -/
theorem part_isStronglyFull : part.IsStronglyFull := by
  refine Partition.isStronglyFull_of_edges fun X hX Y hY hYin v hv ↦ ?_
  have hvY : cell v = some Y := mem_cellSet_singleton.1 hv
  change Y ∈ HV.parents X at hY
  cases X with
  | u k => exact absurd trivial hX
  | u100 => exact absurd trivial hX
  | u101 => exact absurd trivial hX
  | a1 =>
    simp only [HV.parents, List.mem_singleton] at hY
    subst hY
    exact absurd trivial hYin
  | a2 =>
    simp only [HV.parents, List.mem_singleton] at hY
    subst hY
    exact absurd trivial hYin
  | g k =>
    obtain ⟨i, hi⟩ := exists_voter k
    refine ⟨.x i, mem_cellSet_singleton.2 (by simp [part, cell, hi]), ?_, fun h ↦ h⟩
    simp only [HV.parents, List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · rw [eq_a1_of_cell hvY]; simp [LV.parents]
    · rw [eq_a2_of_cell hvY]; simp [LV.parents]
    · exact absurd trivial hYin
  | t' =>
    simp only [HV.parents, List.mem_cons, List.not_mem_nil, or_false] at hY
    have hYg : ∃ k, Y = .g k := by rcases hY with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨k, rfl⟩ := hYg
    obtain ⟨i, -, rfl⟩ := exists_x_of_cell hvY
    exact ⟨.t, mem_cellSet_singleton.2 rfl, List.mem_ofFn.2 ⟨i, rfl⟩, fun h ↦ h⟩

/-! ## Examples 27 and 53: the abstraction is constructive and mechanism-level -/

/-- Every low-level input has a value. -/
theorem inputs_inhabited : ∀ v, low.IsInput v → Nonempty ((ML fX fA1 fA2).Val v) :=
  fun _ _ ↦ ⟨(0 : ℕ)⟩

/-- Every high-level non-input is an output. -/
theorem high_out : ∀ X, ¬ high.IsInput X → high.IsOutput X := fun _ _ ↦ trivial

/-- **Example 27: `(π, τ)` is a constructive abstraction**, for every choice of the voting and
advertisement functions. -/
theorem petition_isConstructive : part.IsConstructive (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) :=
  have hF := Partition.canonicalBoxes_isNormalisedNetworkMap part_isSimple
  Partition.isConstructive_of_isNatural hF part_isSimple
    (Partition.isNatural_of_isLocallyNatural hF inputs_inhabited isLocallyNatural)

/-- **Example 53, `Cart(S)`**: the abstraction is mechanism-level in the free Cartesian category.
This is (2) ⇒ (1) of Theorem 51. -/
theorem mechanismLevel_cart :
    ∃ F, part.IsMechanismLevel .cart F (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) :=
  (Partition.theorem51 .cart (fun h ↦ by cases h) high_out inputs_inhabited τ).2
    ⟨petition_isConstructive, part_isSimple⟩

/-- **Example 53, `Markov(S)`**: the abstraction is mechanism-level in the free Markov category,
since the partition is extra-simple. -/
theorem mechanismLevel_markov :
    ∃ F, part.IsMechanismLevel .markov F (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) :=
  (Partition.theorem51 .markov (fun h ↦ by cases h) high_out inputs_inhabited τ).2
    ⟨petition_isConstructive, part_isExtraSimple⟩

/-- **The abstraction is also mechanism-level in `CD(S)`**, by the corrected Theorem 51, since
the partition is extra-simple and strongly full. -/
theorem mechanismLevel_cd :
    ∃ F, part.IsMechanismLevel .cd F (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) :=
  Partition.mechanismLevel_cd_of_isStronglyFull inputs_inhabited petition_isConstructive
    part_isExtraSimple part_isStronglyFull

/-! ## Sanity checks for Theorem 51 and Lemma 52 -/

/-- **Lemma 52 applies**: the canonical box images are normalised network diagrams, and
`π^S(D_H)` is a network diagram, so `π^S` is structurally well-behaved for `Markov(S)`. -/
theorem lemma52_sanity :
    part.IsFunctorWellBehaved .markov (Partition.canonicalBoxes part_isSimple) ∧
      ((high.doDiagram ∅ {X | high.IsOutput X}).subst
        (Partition.canonicalBoxes part_isSimple)).IsNetwork :=
  have hF := Partition.canonicalBoxes_isNormalisedNetworkMap part_isSimple
  ⟨⟨hF, part_isExtraSimple⟩, (Partition.lemma52 hF high_out).1 ⟨hF, part_isExtraSimple⟩⟩

/-- **(1) ⇒ (2) of Theorem 51 applies**: the mechanism-level abstraction gives back a
constructive abstraction with a simple partition. -/
theorem theorem51_converse_sanity :
    part.IsConstructive (τ (fX := fX) (fA1 := fA1) (fA2 := fA2)) ∧ part.IsWellBehaved .cart :=
  have ⟨_, h⟩ := mechanismLevel_cart (fX := fX) (fA1 := fA1) (fA2 := fA2)
  h.isConstructive_isWellBehaved high_out

/-- **The corrected Theorem 51 in `CD(S)` applies, in both directions**: its hypotheses hold, and
the mechanism-level abstraction in `CD(S)` gives back extra-simple and box-full. -/
theorem theorem51_cd_sanity :
    (∃ F, part.IsMechanismLevel .cd F (τ (fX := fX) (fA1 := fA1) (fA2 := fA2))) ∧ part.IsBoxFull :=
  have h := (Partition.theorem51_cd high_out inputs_inhabited τ).2
    ⟨petition_isConstructive, part_isExtraSimple, part_isStronglyFull.isBoxFull⟩
  ⟨h, ((Partition.theorem51_cd high_out inputs_inhabited τ).1 h).2.2⟩

/-- **Lemma 52 in `Markov(S)` applies, in both directions**: the pruning of `π^S(D_H)` is a
network diagram, and from that alone the box images are normalised network diagrams in
`Markov(S)` and the partition is extra-simple. -/
theorem lemma52_markov_sanity :
    ((high.doDiagram ∅ {X | high.IsOutput X}).subst
        (Partition.canonicalBoxes part_isSimple)).prune.IsNetwork ∧
      part.IsPrunedNetworkMap (Partition.canonicalBoxes part_isSimple) ∧ part.IsExtraSimple :=
  have hF := Partition.canonicalBoxes_isNormalisedNetworkMap part_isSimple
  have h := (Partition.lemma52_markov high_out).1 ⟨hF.isPrunedNetworkMap, part_isExtraSimple⟩
  ⟨h, (Partition.lemma52_markov high_out).2 h⟩

/-- **Definition 24 as a run equation applies**: `τ` of the low-level run opened at the voters
of `T` is the high-level run opened at `T`. -/
theorem tau_solve_sanity (T : Set HV)
    (x : ∀ v, low.IsInput v ∨ v ∈ part.cells T → (ML fX fA1 fA2).Val v) :
    Partition.tauSetting τ ((ML fX fA1 fA2).solve low.acyclic _ x) =
      (MH fX fA1 fA2).solve high.acyclic T
        fun X _ ↦ Partition.tauSetting τ ((ML fX fA1 fA2).solve low.acyclic _ x) X :=
  petition_isConstructive.tau_solve T x

end CompositionalAbstraction.Free.Examples.Petition
