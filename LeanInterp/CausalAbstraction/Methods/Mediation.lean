import LeanInterp.CausalAbstraction.Methods.Patching

/-!
# The three-variable chain of causal mediation (Geiger et al., Section 3.4.1, Remark 53)

Remark 53 takes a neural network `L` and splits its variables into three cells: the inputs, a
hidden vector, and the outputs. Every other variable is forgotten. Merging each cell into one
variable gives a high-level model `H` with three variables `X` (inputs), `Z` (hidden vector) and
`Y` (outputs). The remark then reads complete mediation off the graph of `H`.

This file builds `H` from `L` and proves that it is a constructive abstraction of `L`
(Definition 33). The partition is a map `part : V → Option MedVar`. A low-level variable with
`part X = some c` lies in the cell of `c`; `part X = none` means it is forgotten. The value of a
high-level variable is a setting of its whole cell (`CellVal`), and each cell map is the identity,
as in a variable merge (Definition 37) after a marginalization (Definition 36).

The high-level mechanisms (`chainModel`) say what `L` does.
* `X` keeps the default input of `L`.
* `Z` is the hidden vector that `L` computes on the input `x` (`hiddenOf`).
* `Y` is the output that `L` computes when the input is `x` and the hidden vector is fixed to `z`
  (`outputOf`).

The abstraction theorem (`chainModel_isConstructiveAbstraction`) needs three conditions that the
paper leaves implicit for a neural network.
* `L` is recursive, so every intervention gives one solution (Definition 8).
* Input variables have constant mechanisms (Remark 7).
* No variable outside the output cell reads an output variable (Remark 7: outputs have no
  children among the other variables).

## Main declarations

* `MedVar`, `Mediation.CellVal`: the high-level signature.
* `Mediation.chainModel`: the model `H` of Remark 53.
* `Mediation.chainAlignment`: the alignment that merges each cell.
* `Mediation.chainModel_isConstructiveAbstraction`: `H` abstracts `L`.
-/

namespace CausalAbstraction

universe u v

/-- The three high-level variables of Remark 53: the inputs `X`, the hidden vector `Z` and the
outputs `Y`. -/
inductive MedVar
  | input
  | hidden
  | output
  deriving DecidableEq

/-- The layer of each high-level variable: inputs `0`, hidden `1`, outputs `2`. -/
def MedVar.layer : MedVar → ℕ
  | .input => 0
  | .hidden => 1
  | .output => 2

namespace Mediation

open PartialSetting

variable {V : Type u} {Val : V → Type v} (part : V → Option MedVar)

variable (Val) in
/-- The values of the high-level variable `c`: settings of every low-level variable in its cell.
This is the value set of a merged variable (Definition 37). -/
abbrev CellVal (c : MedVar) : Type (max u v) := ∀ X : {X : V // part X = some c}, Val X.val

/-- Read the cell of `c` off a low-level total setting. -/
def cellPart (c : MedVar) (v : TotalSetting Val) : CellVal Val part c := fun X ↦ v X.val

open Classical in
/-- The low-level hard intervention that fixes the cell of `c` to the setting `z`. -/
noncomputable def cellSetting (c : MedVar) (z : CellVal Val part c) : PartialSetting Val :=
  fun X ↦ if h : part X = some c then some (z ⟨X, h⟩) else none

/-- A cell intervention fixes exactly the variables of its cell. -/
theorem cellSetting_ne_none {c : MedVar} (z : CellVal Val part c) {X : V} (h : part X = some c) :
    cellSetting part c z X ≠ none := by
  simp [cellSetting, h]

/-- A cell intervention leaves the variables of the other cells alone. -/
theorem cellSetting_eq_none {c : MedVar} (z : CellVal Val part c) {X : V} (h : part X ≠ some c) :
    cellSetting part c z X = none := by
  simp [cellSetting, h]

/-- Fixing a cell to the values that a total setting already has agrees with that setting. -/
theorem cellSetting_agreesWith (c : MedVar) (v : TotalSetting Val) :
    (cellSetting part c (cellPart part c v)).AgreesWith v := by
  intro X x hX
  by_cases h : part X = some c
  · simp only [cellSetting, h, dite_true, Option.some.injEq] at hX
    exact hX ▸ rfl
  · simp [cellSetting, h] at hX

/-- If every variable that `a` fixes is also fixed by `k`, then doing `a` and then `k` is doing
`k`: the later intervention overwrites everything. -/
theorem mul_eq_right_of_covers {a k : PartialSetting Val} (h : ∀ X, a X ≠ none → k X ≠ none) :
    a * k = k := by
  funext X
  rw [mul_apply]
  cases hk : k X with
  | some y => rfl
  | none =>
    by_contra hne
    exact h X (by simpa [hk] using hne) hk

/-! ## Conditions on the low-level network -/

variable (L : CausalModel Val)

/-- Input variables have constant mechanisms (Remark 7): their default value is overwritten by
every input intervention. -/
def InputsConstant : Prop :=
  ∀ X, part X = some .input → ∀ v w : TotalSetting Val, L.mech X v = L.mech X w

/-- No variable outside the output cell reads an output variable (Remark 7: outputs have no
children). Two settings that agree off the output cell give the same value to every other
mechanism. -/
def OutputsUnread : Prop :=
  ∀ X, part X ≠ some .output → ∀ v w : TotalSetting Val,
    (∀ Y, part Y ≠ some .output → v Y = w Y) → L.mech X v = L.mech X w

/-- Every cell is non-empty, as Definition 31 requires of an alignment. -/
def CellsNonempty : Prop := ∀ c, ∃ X, part X = some c

/-! ## Two facts about runs of a recursive model -/

section Runs

variable {L} [∀ X, Nonempty (Val X)]

/-- The solution of a recursive model under a hard intervention is a solution. -/
theorem solve_mem_hard (hL : L.IsRecursive) (i : PartialSetting Val) :
    (L.intervene (hard i)).solve ∈ (L.intervene (hard i)).solutions :=
  (L.intervene (hard i)).solve_mem (hL.hard i).existsUnique_solution.exists

/-- Fixing variables to the values they already take changes nothing. -/
theorem solve_mul_of_agreesWith (hL : L.IsRecursive) {i k : PartialSetting Val}
    (hk : k.AgreesWith (L.intervene (hard i)).solve) :
    (L.intervene (hard (i * k))).solve = (L.intervene (hard i)).solve :=
  solve_hard_mul_of_agreesWith (hL.hard i).existsUnique_solution
    (hL.hard (i * k)).existsUnique_solution hk

/-- When no other variable reads the outputs, fixing outputs does not move any other variable. -/
theorem solve_mul_outputs (hL : L.IsRecursive) (hout : OutputsUnread part L)
    (i o : PartialSetting Val) (ho : ∀ X, part X ≠ some .output → o X = none) (X : V)
    (hX : part X ≠ some .output) :
    (L.intervene (hard (i * o))).solve X = (L.intervene (hard i)).solve X := by
  classical
  obtain ⟨r, hwf, hreads⟩ := hL
  have hL : L.IsRecursive := ⟨r, hwf, hreads⟩
  set s₁ := (L.intervene (hard i)).solve
  set s₂ := (L.intervene (hard (i * o))).solve
  have h₁ : ∀ Y, s₁ Y = (L.intervene (hard i)).mech Y s₁ := solve_mem_hard hL i
  have h₂ : ∀ Y, s₂ Y = (L.intervene (hard (i * o))).mech Y s₂ := solve_mem_hard hL (i * o)
  induction X using hwf.induction with
  | _ X ih =>
    rw [h₂ X, h₁ X, CausalModel.intervene_mech, CausalModel.intervene_mech]
    have hio : (i * o) X = i X := by rw [mul_apply, ho X hX]; rfl
    cases hiX : i X with
    | some x =>
      rw [hard_apply_of_some (hio.trans hiX), hard_apply_of_some hiX]
    | none =>
      rw [hard_apply_of_none (hio.trans hiX), hard_apply_of_none hiX]
      -- Replace the outputs of `s₂` by those of `s₁`; the mechanism of `X` ignores them.
      let w : TotalSetting Val := fun Y ↦ if part Y = some .output then s₁ Y else s₂ Y
      have hw : L.mech X s₂ = L.mech X w :=
        hout X hX s₂ w fun Y hY ↦ by simp [w, hY]
      rw [hw]
      refine hreads X w s₁ fun Y hYX ↦ ?_
      by_cases hY : part Y = some .output
      · simp [w, hY]
      · simp only [w, hY, ite_false]
        exact ih Y hYX hY

end Runs

/-! ## The high-level model `H` -/

/-- The hidden vector that `L` computes on the input `x`. -/
noncomputable def hiddenOf [∀ X, Nonempty (Val X)] (x : CellVal Val part .input) :
    CellVal Val part .hidden :=
  cellPart part .hidden (L.intervene (hard (cellSetting part .input x))).solve

/-- The outputs that `L` computes on the input `x` when the hidden vector is fixed to `z`. -/
noncomputable def outputOf [∀ X, Nonempty (Val X)] (x : CellVal Val part .input)
    (z : CellVal Val part .hidden) : CellVal Val part .output :=
  cellPart part .output
    (L.intervene (hard (cellSetting part .input x * cellSetting part .hidden z))).solve

/-- **The chain model `H` of Remark 53.** The input variable keeps the default input of `L`. The
hidden variable is the hidden vector that `L` computes from the input. The output variable is what
`L` outputs from the input and the hidden vector. -/
noncomputable def chainModel [∀ X, Nonempty (Val X)] : CausalModel (CellVal Val part) :=
  ⟨fun
    | .input => fun _ ↦ cellPart part .input L.solve
    | .hidden => fun t ↦ hiddenOf part L (t .input)
    | .output => fun t ↦ outputOf part L (t .input) (t .hidden)⟩

/-- The chain model is recursive: each mechanism reads only earlier layers. -/
theorem chainModel_isRecursive [∀ X, Nonempty (Val X)] : (chainModel part L).IsRecursive := by
  refine ⟨fun a b ↦ a.layer < b.layer, (measure MedVar.layer).wf, ?_⟩
  intro c t w h
  cases c
  · rfl
  · change hiddenOf part L (t .input) = hiddenOf part L (w .input)
    rw [h .input (by decide)]
  · change outputOf part L (t .input) (t .hidden) = outputOf part L (w .input) (w .hidden)
    rw [h .input (by decide), h .hidden (by decide)]

/-! ## The alignment -/

/-- **The alignment of Remark 53.** Each cell becomes one high-level variable whose value is the
setting of the cell; the cell maps are identities; unassigned variables are forgotten. -/
noncomputable def chainAlignment [∀ X, Nonempty (Val X)] (hne : CellsNonempty part) :
    Alignment Val (CellVal Val part) where
  cell := part
  cell_nonempty := hne
  map c v := some (cellPart part c v)
  map_local c v w h := by
    simp only [Option.some.injEq]
    funext X
    exact h X.val X.property
  map_surjective c z := by
    classical
    refine ⟨fun X ↦ if h : part X = some c then z ⟨X, h⟩ else Classical.arbitrary _, ?_⟩
    simp only [Option.some.injEq]
    funext X
    simp [cellPart, X.property]

variable [∀ X, Nonempty (Val X)] {part} {hne : CellsNonempty part}

open Classical in
/-- What an aligned intervention looks like: it leaves forgotten variables alone, fixes each cell
completely or not at all, and goes to the high-level intervention that reads the fixed cells. -/
theorem chainAlignment_interventionMap {xL : PartialSetting Val}
    {xH : PartialSetting (CellVal Val part)}
    (h : (chainAlignment part hne).interventionMap xL = some xH) :
    (∀ X, part X = none → xL X = none) ∧
      (∀ c, (chainAlignment part hne).FixesCell xL c ∨ (chainAlignment part hne).AvoidsCell xL c) ∧
      ∀ c, xH c = if (chainAlignment part hne).FixesCell xL c then
        some (cellPart part c (xL.overwrite fun _ ↦ Classical.arbitrary _)) else none := by
  unfold Alignment.interventionMap at h
  split_ifs at h with hal
  cases h
  exact ⟨hal.2.1, fun c ↦ (hal.2.2 c).1, fun c ↦ rfl⟩

/-- A low-level variable fixed by an aligned intervention lies in a cell that the intervention
fixes, so it is neither forgotten nor in an avoided cell. -/
theorem part_of_fixed {xL : PartialSetting Val}
    (hforget : ∀ X, part X = none → xL X = none) {c : MedVar}
    (havoid : (chainAlignment part hne).AvoidsCell xL c) {X : V} (hX : xL X ≠ none) :
    ∃ c', part X = some c' ∧ c' ≠ c := by
  cases hp : part X with
  | none => exact absurd (hforget X hp) hX
  | some c' =>
    refine ⟨c', rfl, fun hc ↦ hX (havoid X ?_)⟩
    change part X = some c
    rw [hp, hc]

/-! ## `H` abstracts `L` -/

variable {L}

variable (part) in
/-- The part of an intervention that leaves the outputs alone. -/
noncomputable def offOutputs (xL : PartialSetting Val) : PartialSetting Val :=
  open Classical in fun X ↦ if part X = some .output then none else xL X

variable (part) in
/-- The part of an intervention on the outputs. -/
noncomputable def onOutputs (xL : PartialSetting Val) : PartialSetting Val :=
  open Classical in fun X ↦ if part X = some .output then xL X else none

omit [∀ X, Nonempty (Val X)] in
variable (part) in
/-- Every intervention is its off-output part followed by its output part. -/
theorem offOutputs_mul_onOutputs (xL : PartialSetting Val) :
    offOutputs part xL * onOutputs part xL = xL := by
  funext X
  by_cases h : part X = some .output <;>
    simp only [mul_apply, offOutputs, onOutputs, h, ite_true, ite_false, Option.or_none]
  cases xL X <;> rfl

/-- The hidden cell of an aligned run that leaves the hidden cell alone is the hidden vector that
`L` computes from the run's input cell. -/
theorem hidden_of_avoid (hL : L.IsRecursive) (hout : OutputsUnread part L) {xL : PartialSetting Val}
    (hforget : ∀ X, part X = none → xL X = none)
    (havoid : (chainAlignment part hne).AvoidsCell xL .hidden) :
    cellPart part .hidden (L.intervene (hard xL)).solve =
      hiddenOf part L (cellPart part .input (L.intervene (hard xL)).solve) := by
  set a := offOutputs part xL
  have hoff : ∀ X, part X ≠ some .output →
      (L.intervene (hard xL)).solve X = (L.intervene (hard a)).solve X := by
    intro X hX
    conv_lhs => rw [← offOutputs_mul_onOutputs part xL]
    exact solve_mul_outputs part hL hout a _ (fun Y hY ↦ by simp [onOutputs, hY]) X hX
  have hin_ne : MedVar.input ≠ .output := by decide
  have hhid_ne : MedVar.hidden ≠ .output := by decide
  set k := cellSetting part .input (cellPart part .input (L.intervene (hard xL)).solve)
  -- `k` fixes the inputs to their values in the run of `a`.
  have hk : k.AgreesWith (L.intervene (hard a)).solve := by
    intro X x hX
    have hpX : part X = some .input := by
      by_contra hp; simp [k, cellSetting, hp] at hX
    rw [← cellSetting_agreesWith part .input _ X x hX]
    exact (hoff X (by rw [hpX]; exact fun h ↦ hin_ne (Option.some_injective _ h))).symm
  -- `a` fixes only inputs, all of which `k` overwrites.
  have hak : a * k = k := by
    refine mul_eq_right_of_covers fun X haX ↦ cellSetting_ne_none part _ ?_
    by_cases hpo : part X = some .output
    · simp [a, offOutputs, hpo] at haX
    · have haX' : xL X ≠ none := by simpa [a, offOutputs, hpo] using haX
      obtain ⟨c', hc', hne'⟩ := part_of_fixed hforget havoid haX'
      cases c'
      · exact hc'
      · exact absurd rfl hne'
      · exact absurd hc' hpo
  have hrun : (L.intervene (hard k)).solve = (L.intervene (hard a)).solve := by
    rw [← hak]; exact solve_mul_of_agreesWith hL hk
  funext X
  have hX : part X.val ≠ some .output := by
    rw [X.property]; exact fun h ↦ hhid_ne (Option.some_injective _ h)
  simp only [hiddenOf, cellPart]
  rw [hoff X.val hX, ← hrun]

/-- The output cell of an aligned run that leaves the output cell alone is what `L` outputs from
the run's input and hidden cells. -/
theorem output_of_avoid (hL : L.IsRecursive) {xL : PartialSetting Val}
    (hforget : ∀ X, part X = none → xL X = none)
    (havoid : (chainAlignment part hne).AvoidsCell xL .output) :
    cellPart part .output (L.intervene (hard xL)).solve =
      outputOf part L (cellPart part .input (L.intervene (hard xL)).solve)
        (cellPart part .hidden (L.intervene (hard xL)).solve) := by
  set s := (L.intervene (hard xL)).solve
  set k := cellSetting part .input (cellPart part .input s) *
    cellSetting part .hidden (cellPart part .hidden s)
  have hk : k.AgreesWith s := by
    intro X x hX
    simp only [k, mul_apply] at hX
    cases hh : cellSetting part .hidden (cellPart part .hidden s) X with
    | some y =>
      rw [hh] at hX; cases hX
      exact cellSetting_agreesWith part .hidden s X _ hh
    | none =>
      rw [hh, Option.none_or] at hX
      exact cellSetting_agreesWith part .input s X x hX
  have hxk : xL * k = k := by
    refine mul_eq_right_of_covers fun X hX ↦ ?_
    obtain ⟨c', hc', hne'⟩ := part_of_fixed hforget havoid hX
    simp only [k, mul_apply]
    cases c'
    · rw [cellSetting_eq_none part _ (by rw [hc']; decide)]
      simpa using cellSetting_ne_none part _ hc'
    · exact fun h ↦ cellSetting_ne_none part _ hc' (Option.or_eq_none_iff.1 h).1
    · exact absurd rfl hne'
  have hrun : (L.intervene (hard k)).solve = s := by
    rw [← hxk]; exact solve_mul_of_agreesWith hL hk
  rw [outputOf, hrun]

/-- The input cell of an aligned run that leaves the input cell alone is the default input. -/
theorem input_of_avoid (hL : L.IsRecursive) (hin : InputsConstant part L) {xL : PartialSetting Val}
    (havoid : (chainAlignment part hne).AvoidsCell xL .input) :
    cellPart part .input (L.intervene (hard xL)).solve = cellPart part .input L.solve := by
  funext X
  have hfree : xL X.val = none := havoid X.val X.property
  have h₁ := solve_mem_hard hL xL X.val
  have h₂ := solve_mem_hard hL 1 X.val
  rw [CausalModel.intervene_mech, hard_apply_of_none hfree] at h₁
  rw [hard_one, CausalModel.intervene_one] at h₂
  simp only [cellPart]
  rw [h₁, h₂]
  exact hin X.val X.property _ _

/-- **Remark 53, the abstraction.** The chain model `H` is a constructive abstraction of `L` under
the alignment that merges the input, hidden and output cells (Definition 33, Equation 3). We
assume that `L` is recursive, that inputs have constant mechanisms and that no other variable
reads an output. -/
theorem chainModel_isConstructiveAbstraction (hL : L.IsRecursive) (hin : InputsConstant part L)
    (hout : OutputsUnread part L) :
    IsConstructiveAbstraction L (chainModel part L) (chainAlignment part hne) := by
  classical
  intro xL xH hmap
  obtain ⟨hforget, hcells, hxH⟩ := chainAlignment_interventionMap hmap
  set s := (L.intervene (hard xL)).solve
  set t : TotalSetting (CellVal Val part) := fun c ↦ cellPart part c s
  have hs := solve_mem_hard hL xL
  have hfixed : xL.AgreesWith s := ((mem_solutions_hard L xL s).1 hs).1
  have ht : t ∈ ((chainModel part L).intervene (hard xH)).solutions := by
    rw [mem_solutions_hard]
    refine ⟨fun c z hc ↦ ?_, fun c hc ↦ ?_⟩
    · -- A fixed cell holds the values that the low-level intervention gives it.
      rw [hxH c] at hc
      split_ifs at hc with hfix
      cases hc
      funext X
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hfix X.val X.property)
      simp [t, cellPart, PartialSetting.overwrite, hx, hfixed X.val x hx]
    · -- A free cell holds what the chain model computes.
      have havoid : (chainAlignment part hne).AvoidsCell xL c := by
        refine (hcells c).resolve_left fun hfix ↦ ?_
        rw [hxH c] at hc
        simp [hfix] at hc
      cases c
      · exact input_of_avoid hL hin havoid
      · exact hidden_of_avoid hL hout hforget havoid
      · exact output_of_avoid hL hforget havoid
  rw [solutionsCorrespond_iff_of_unique (hL.hard xL).existsUnique_solution
    ((chainModel_isRecursive part L).hard xH).existsUnique_solution,
    CausalModel.solve_eq _ ((chainModel_isRecursive part L).hard xH).existsUnique_solution ht,
    Alignment.tau_eq_some]
  intro c
  rfl

end Mediation

end CausalAbstraction
