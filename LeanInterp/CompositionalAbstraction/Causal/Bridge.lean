import LeanInterp.CompositionalAbstraction.Causal.Constructive
import LeanInterp.CausalAbstraction.Approximate

/-!
# Bridge: Lorenz and Tull's constructive abstraction against Geiger et al.'s

The library already formalizes constructive abstraction in the sense of Geiger et al.
(`CausalAbstraction.IsConstructiveAbstraction`, their Definition 33). That notion checks one
equation (their Equation (3)) for every **aligned** low-level hard intervention: one that fixes
whole cells, leaves the forgotten cell alone, and has finite support.

Lorenz and Tull's constructive abstraction (Definition 24) only asks about interventions that fix
the inputs, because the inputs of an open model have no mechanism. This file proves that the two
notions agree on exactly those interventions.

* `VariableAlignment.toAlignment` turns a disjoint variable alignment with non-empty cells into a
  Geiger alignment. Its cell maps are total, and the low-level variables outside every cell form
  Geiger's forgotten cell `⊥`.
* `VariableAlignment.interventionMap_fix`: Geiger's intervention map `ω^π` sends the low-level
  intervention "inputs `i`, cells of `S` set to `s`" to the high-level intervention
  "inputs `τ(i)`, `S` set to `τ(s)`". This is the concrete Do-intervention of Corollary 26.
* `VariableAlignment.isConstructive_iff_geiger` (the bridge): if the low-level model has finitely
  many variables, the L-T notion holds exactly when the high-level non-inputs are outputs and
  Geiger's Equation (3) holds for every aligned intervention that fixes every input cell.
* `VariableAlignment.isConstructive_of_geiger`: so a Geiger constructive abstraction, between
  open models whose high-level non-inputs are outputs, is an L-T constructive abstraction.

The converse of the last statement fails. Geiger's notion also constrains interventions that leave
inputs free, and then the input mechanisms matter, which L-T ignore. The example file
`Examples/InputMechanism.lean` gives a counterexample.
-/

namespace CompositionalAbstraction.Causal

open CausalAbstraction

universe u v u' v'

/-! ## Fixing two disjoint sets of variables -/

namespace OpenModel

variable {V : Type u} {Val : V → Type v} {P Q : Set V} (p : Setting Val P) (q : Setting Val Q)

/-- Fixing `P` and then `Q`: on `Q` the later assignment wins. -/
theorem fix_mul_fix_of_mem_right {y : V} (hy : y ∈ Q) :
    (fix P p * fix Q q) y = some (q ⟨y, hy⟩) := by
  rw [PartialSetting.mul_apply, fix_of_mem _ hy]
  rfl

/-- Fixing `P` and then `Q`: on `P` outside `Q` the first assignment stays. -/
theorem fix_mul_fix_of_mem_left {y : V} (hy : y ∈ P) (hyQ : y ∉ Q) :
    (fix P p * fix Q q) y = some (p ⟨y, hy⟩) := by
  rw [PartialSetting.mul_apply, fix_of_not_mem _ hyQ, fix_of_mem _ hy]
  rfl

/-- Fixing `P` and then `Q` leaves every other variable free. -/
theorem fix_mul_fix_of_not_mem {y : V} (hyP : y ∉ P) (hyQ : y ∉ Q) :
    (fix P p * fix Q q) y = none := by
  rw [PartialSetting.mul_apply, fix_of_not_mem _ hyQ, fix_of_not_mem _ hyP]
  rfl

end OpenModel

open OpenModel

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  {L : OpenModel ValL} {H : OpenModel ValH}

namespace VariableAlignment

variable (A : VariableAlignment L H)

/-! ## From a disjoint variable alignment to a Geiger alignment -/

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- A low-level variable owned by `X` lies in `π(S)` exactly when `X ∈ S`: cells are disjoint. -/
theorem mem_cellSet_of_cell {S : Set VH} {y : VL} {X : VH} (hy : A.cell y = some X) :
    y ∈ A.cellSet S ↔ X ∈ S := by
  constructor
  · rintro ⟨X', hX', hy'⟩
    rw [hy] at hy'
    cases hy'
    exact hX'
  · intro hX
    exact ⟨X, hX, hy⟩

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- A low-level variable in no cell lies in no `π(S)`. -/
theorem not_mem_cellSet_of_cell_none {S : Set VH} {y : VL} (hy : A.cell y = none) :
    y ∉ A.cellSet S := by
  rintro ⟨X, -, hy'⟩
  rw [hy] at hy'
  cases hy'

/-- **The induced Geiger alignment** (Definition 31 of Geiger et al.). The partition is the same;
the variables in no cell form the forgotten cell `⊥`. The cell map `π_X` applies `τ_X` to the
values on the cell of `X`, so it is total. We need every cell to be non-empty, as Geiger et al.
require. -/
def toAlignment (hne : ∀ X, (A.cellOf X).Nonempty) : Alignment ValL ValH where
  cell := A.cell
  cell_nonempty X := let ⟨y, hy⟩ := hne X; ⟨y, hy⟩
  map X v := some (A.tau X fun y ↦ v y)
  map_local X v w h := by
    have : (fun y : {y | A.cell y = some X} ↦ v y) = (fun y : {y | A.cell y = some X} ↦ w y) :=
      funext fun y ↦ h y y.property
    rw [this]
  map_surjective X x := by
    classical
    obtain ⟨c, hc⟩ := A.tau_surjective X x
    refine ⟨fun y ↦ if h : A.cell y = some X then c ⟨y, h⟩ else Classical.arbitrary _, ?_⟩
    have : (fun y : {y | A.cell y = some X} ↦
        if h : A.cell y = some X then c ⟨y, h⟩ else Classical.arbitrary _) = c := by
      funext y
      split_ifs with h
      · rfl
      · exact absurd y.property h
    rw [this, hc]

variable (hne : ∀ X, (A.cellOf X).Nonempty)

omit [∀ X, Nonempty (ValH X)] in
/-- The induced map `τ^π` on total settings (Geiger's Equation (5)) is total: it reads each
high-level variable off its cell with `τ_X`. -/
theorem toAlignment_tau (v : TotalSetting ValL) :
    (A.toAlignment hne).tau v = some fun X ↦ A.tau X fun y ↦ v y :=
  (Alignment.tau_eq_some _).2 fun _ ↦ rfl

/-! ## Geiger's intervention map on concrete Do-interventions -/

section FixPair

variable {S : Set VH} (hS : S ⊆ H.inputsᶜ) (i : Setting ValL (A.cellSet H.inputs))
  (s : Setting ValL (A.cellSet S))

omit [∀ X, Nonempty (ValH X)] in
include hS in
/-- The low-level intervention "inputs `i`, cells of `S` set to `s`" fixes the whole cell of `X`
exactly when `X` is an input or lies in `S`. -/
theorem fixesCell_fix_iff (X : VH) :
    (A.toAlignment hne).FixesCell (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s) X ↔
      X ∈ H.inputs ∨ X ∈ S := by
  constructor
  · intro hfix
    by_contra hX
    rw [not_or] at hX
    obtain ⟨y, hy⟩ := hne X
    apply hfix y hy
    exact fix_mul_fix_of_not_mem _ _ ((A.mem_cellSet_of_cell hy).not.2 hX.1)
      ((A.mem_cellSet_of_cell hy).not.2 hX.2)
  · rintro hX y hy
    rcases hX with hX | hX
    · have hyS : y ∉ A.cellSet S := (A.mem_cellSet_of_cell hy).not.2 fun h ↦ hS h hX
      rw [fix_mul_fix_of_mem_left _ _ ((A.mem_cellSet_of_cell hy).2 hX) hyS]
      exact Option.some_ne_none _
    · rw [fix_mul_fix_of_mem_right _ _ ((A.mem_cellSet_of_cell hy).2 hX)]
      exact Option.some_ne_none _

omit [∀ X, Nonempty (ValH X)] in
include hS in
/-- The intervention "inputs `i`, cells of `S` set to `s`" is aligned in Geiger's sense
(Remark 32), provided its support is finite. -/
theorem isAligned_fix
    (hfin : (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s).support.Finite) :
    (A.toAlignment hne).IsAligned (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s) := by
  refine ⟨hfin, fun y hy ↦ ?_, fun X ↦ ⟨?_, fun _ ↦ rfl⟩⟩
  · exact fix_mul_fix_of_not_mem _ _ (A.not_mem_cellSet_of_cell_none hy)
      (A.not_mem_cellSet_of_cell_none hy)
  · by_cases hX : X ∈ H.inputs ∨ X ∈ S
    · exact Or.inl ((A.fixesCell_fix_iff hne hS i s X).2 hX)
    · rw [not_or] at hX
      refine Or.inr fun y hy ↦ ?_
      exact fix_mul_fix_of_not_mem _ _ ((A.mem_cellSet_of_cell hy).not.2 hX.1)
        ((A.mem_cellSet_of_cell hy).not.2 hX.2)

omit [∀ X, Nonempty (ValH X)] in
include hS in
/-- **Geiger's `ω^π` on concrete Do-interventions.** The low-level intervention "inputs `i`, cells
of `S` set to `s`" goes to the high-level intervention "inputs `τ(i)`, `S` set to `τ(s)`". This
is the map `Do(π(S) = s) ↦ Do(S = τ(s))` of Corollary 26, with the inputs fixed too. -/
theorem interventionMap_fix
    (hfin : (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s).support.Finite) :
    (A.toAlignment hne).interventionMap (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s) =
      some (fix H.inputs (A.tauSet H.inputs i) * fix S (A.tauSet S s)) := by
  rw [Alignment.interventionMap,
    ite_eq_left_of_eq_true _ _ (eq_true (A.isAligned_fix hne hS i s hfin))]
  congr 1
  funext X
  by_cases hXS : X ∈ S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((A.fixesCell_fix_iff hne hS i s X).2 (Or.inr hXS))),
      fix_mul_fix_of_mem_right _ _ hXS]
    change some (A.tau X _) = some (A.tau X _)
    congr 2
    funext y
    simp only [PartialSetting.overwrite]
    rw [fix_mul_fix_of_mem_right _ _ (show (y : VL) ∈ A.cellSet S from ⟨X, hXS, y.property⟩)]
    rfl
  · by_cases hXi : X ∈ H.inputs
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((A.fixesCell_fix_iff hne hS i s X).2 (Or.inl hXi))),
        fix_mul_fix_of_mem_left _ _ hXi hXS]
      change some (A.tau X _) = some (A.tau X _)
      congr 2
      funext y
      simp only [PartialSetting.overwrite]
      rw [fix_mul_fix_of_mem_left _ _ (show (y : VL) ∈ A.cellSet H.inputs from ⟨X, hXi, y.property⟩)
        ((A.mem_cellSet_of_cell y.property).not.2 hXS)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _
          (eq_false fun h ↦ (A.fixesCell_fix_iff hne hS i s X).1 h |>.elim hXi hXS),
        fix_mul_fix_of_not_mem _ _ hXi hXS]

include hS in
/-- On a concrete Do-intervention, L-T's Equation (21) gives Geiger's Equation (3). The proof:
both intervened models have one solution; on inputs both runs show the fixed values, and on the
other high-level variables (all outputs) Equation (21) applies. -/
theorem IsConstructive.solutionsCorrespond_fix (h : A.IsConstructive) :
    SolutionsCorrespond (A.toAlignment hne).tau
      L.model (hard (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s))
      H.model (hard (fix H.inputs (A.tauSet H.inputs i) * fix S (A.tauSet S s))) := by
  rw [solutionsCorrespond_iff_of_unique (L.existsUnique_solution _) (H.existsUnique_solution _)]
  change (A.toAlignment hne).tau (L.run _) = some (H.run _)
  rw [toAlignment_tau]
  congr 1
  funext X
  by_cases hX : X ∈ H.inputs
  · have hlow : (fun y : {y | A.cell y = some X} ↦
        L.run (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s) y) =
        fun y : {y | A.cell y = some X} ↦ i ⟨y, ⟨X, hX, y.property⟩⟩ := by
      funext y
      exact L.run_eq_of_fix (fix_mul_fix_of_mem_left _ _
        (show (y : VL) ∈ A.cellSet H.inputs from ⟨X, hX, y.property⟩)
        ((A.mem_cellSet_of_cell y.property).not.2 fun h ↦ hS h hX))
    rw [hlow, H.run_eq_of_fix (fix_mul_fix_of_mem_left _ _ hX fun h ↦ hS h hX)]
    rfl
  · exact h.commutes_at hS i s (h.nonInputs_sub_outputs hX)

end FixPair

/-! ## The bridge theorem -/

omit [∀ X, Nonempty (ValH X)] in
/-- An aligned low-level intervention that fixes every input cell is a concrete Do-intervention:
it fixes the input cells to some `i` and the cells of some set `S` of non-inputs to some `s`. -/
theorem eq_fix_of_isAligned {xL : PartialSetting ValL}
    (hal : (A.toAlignment hne).IsAligned xL)
    (hin : ∀ X ∈ H.inputs, (A.toAlignment hne).FixesCell xL X) :
    ∃ (S : Set VH) (_ : S ⊆ H.inputsᶜ) (i : Setting ValL (A.cellSet H.inputs))
      (s : Setting ValL (A.cellSet S)), xL = fix (A.cellSet H.inputs) i * fix (A.cellSet S) s := by
  let arb : TotalSetting ValL := fun _ ↦ Classical.arbitrary _
  refine ⟨{X | X ∉ H.inputs ∧ (A.toAlignment hne).FixesCell xL X}, fun X hX ↦ hX.1,
    fun y ↦ xL.overwrite arb y, fun y ↦ xL.overwrite arb y, ?_⟩
  have hsome : ∀ y, xL y ≠ none → xL y = some (xL.overwrite arb y) := by
    intro y hy
    simp only [PartialSetting.overwrite]
    cases hxy : xL y with
    | none => exact absurd hxy hy
    | some a => rfl
  apply PartialSetting.ext
  intro y
  cases hy : A.cell y with
  | none =>
    rw [fix_mul_fix_of_not_mem _ _ (A.not_mem_cellSet_of_cell_none hy)
      (A.not_mem_cellSet_of_cell_none hy)]
    exact hal.2.1 y hy
  | some X =>
    by_cases hXS : X ∉ H.inputs ∧ (A.toAlignment hne).FixesCell xL X
    · rw [fix_mul_fix_of_mem_right _ _ ((A.mem_cellSet_of_cell hy).2 hXS)]
      exact hsome y (hXS.2 y hy)
    · have hyS := (A.mem_cellSet_of_cell (S := {X | X ∉ H.inputs ∧
        (A.toAlignment hne).FixesCell xL X}) hy).not.2 hXS
      by_cases hXi : X ∈ H.inputs
      · rw [fix_mul_fix_of_mem_left _ _ ((A.mem_cellSet_of_cell hy).2 hXi) hyS]
        exact hsome y (hin X hXi y hy)
      · have hfix : ¬ (A.toAlignment hne).FixesCell xL X := fun h ↦ hXS ⟨hXi, h⟩
        rw [fix_mul_fix_of_not_mem _ _ ((A.mem_cellSet_of_cell hy).not.2 hXi) hyS]
        exact ((hal.2.2 X).1.resolve_left hfix) y hy

/-- **Bridge theorem (L-T Definition 24 against Geiger et al. Definition 33).** Let the low-level
model have finitely many variables and every cell be non-empty. Then the disjoint variable
alignment is a constructive abstraction in the sense of Lorenz and Tull exactly when

1. every high-level non-input is an output, and
2. Geiger's Equation (3) holds, for the induced Geiger alignment, at every aligned low-level hard
   intervention that fixes every input cell.

Geiger's Definition 33 asks for (2) at all aligned interventions, including those that leave an
input cell free. -/
theorem isConstructive_iff_geiger [Finite VL] :
    A.IsConstructive ↔ H.inputsᶜ ⊆ H.outputs ∧
      ∀ xL xH, (A.toAlignment hne).interventionMap xL = some xH →
        (∀ X ∈ H.inputs, (A.toAlignment hne).FixesCell xL X) →
        SolutionsCorrespond (A.toAlignment hne).tau L.model (hard xL) H.model (hard xH) := by
  constructor
  · intro h
    refine ⟨h.nonInputs_sub_outputs, fun xL xH hmap hin ↦ ?_⟩
    have hal : (A.toAlignment hne).IsAligned xL := by
      by_contra hal
      rw [Alignment.interventionMap, ite_eq_right_of_eq_false _ _ (eq_false hal)] at hmap
      cases hmap
    obtain ⟨S, hS, i, s, rfl⟩ := A.eq_fix_of_isAligned hne hal hin
    rw [A.interventionMap_fix hne hS i s hal.1] at hmap
    cases hmap
    exact IsConstructive.solutionsCorrespond_fix A hne hS i s h
  · rintro ⟨hout, hgeiger⟩
    refine ⟨hout, fun S hS i s ↦ ?_⟩
    have hmap := A.interventionMap_fix hne hS i s (Set.toFinite _)
    have hin : ∀ X ∈ H.inputs, (A.toAlignment hne).FixesCell
        (fix (A.cellSet H.inputs) i * fix (A.cellSet S) s) X :=
      fun X hX ↦ (A.fixesCell_fix_iff hne hS i s X).2 (Or.inl hX)
    have hsol := (hgeiger _ _ hmap hin).tau_solve (L.existsUnique_solution _)
      (H.existsUnique_solution _)
    rw [toAlignment_tau] at hsol
    funext X
    exact congrFun (Option.some_injective _ hsol) X

/-- **Bridge theorem, Geiger to L-T.** A constructive abstraction in the sense of Geiger et al.
(Definition 33) between open models, whose high-level non-inputs are outputs, is a constructive
abstraction in the sense of Lorenz and Tull (Definition 24). Two hypotheses go beyond the paper's
setting: the low-level model has finitely many variables (`[Finite VL]`), and every cell `π(X)` is
non-empty (`hne`, needed to build the Geiger alignment `A.toAlignment hne`). -/
theorem isConstructive_of_geiger [Finite VL] (hout : H.inputsᶜ ⊆ H.outputs)
    (h : IsConstructiveAbstraction L.model H.model (A.toAlignment hne)) : A.IsConstructive :=
  (A.isConstructive_iff_geiger hne).2 ⟨hout, fun xL xH hmap _ ↦ h xL xH hmap⟩

end VariableAlignment

end CompositionalAbstraction.Causal
