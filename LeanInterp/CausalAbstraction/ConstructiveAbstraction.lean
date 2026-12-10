import LeanInterp.CausalAbstraction.ExactTransformation

/-!
# Constructive causal abstraction (Geiger et al., Sections 2.3.2 and 2.3.3)

A high-level model `H` abstracts a low-level model `L` *constructively* when each high-level
variable stands for a cluster of low-level variables. An **alignment** (Definition 31) says which
cluster: it partitions the low-level variables into one non-empty cell per high-level variable,
plus a cell `⊥` of forgotten variables. For each high-level variable `X_H` it also gives a partial
surjective map `π_{X_H}` from settings of its cell to values of `X_H`.

The alignment induces the two maps of an exact transformation (Remark 32). The map `τ^π` reads a
low-level total setting cell by cell. The map `ω^π` sends a low-level hard intervention that fixes
whole cells to the high-level hard intervention that fixes the corresponding variables. `H` is a
**constructive abstraction** of `L` when the diagram of Definition 25 commutes for these maps
(Definition 33).

Section 2.3.3 decomposes every alignment into three elementary ones. **Marginalization** forgets
some variables (Definition 36). **Variable merge** turns each cell of a partition into one
variable whose values are settings of the cell (Definition 37). **Value merge** coarsens the
values of each variable (Definition 38). Alignments compose (Definition 39), and every alignment
is a marginalization, then a variable merge, then a value merge (Proposition 40).

## How we encode the cell maps

The paper's `π_{X_H}` takes a setting of the cell `Π_{X_H}`. We let it take a whole low-level
total setting and require that it read only the cell (`map_local`). This is the same device that
the paper uses for mechanisms (Remark 6). It avoids dependent types for cell settings, which makes
composition of alignments and Proposition 40 statements about plain functions.

## Main declarations

* `Alignment`: Definition 31.
* `Alignment.tau`, `Alignment.interventionMap`: Remark 32, Equations (4) and (5).
* `IsConstructiveAbstraction`: Definition 33.
* `Alignment.marginalization`, `Alignment.variableMerge`, `Alignment.valueMerge`:
  Definitions 36, 37 and 38.
* `Alignment.comp`: Definition 39.
* `Alignment.decompose`: Proposition 40.
-/

namespace CausalAbstraction

universe u v u' v' u'' v''

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}

/-- **Definition 31 (alignment)** between a low-level signature `(VL, ValL)` and a high-level
signature `(VH, ValH)`. -/
structure Alignment (ValL : VL → Type v) (ValH : VH → Type v') where
  /-- The partition `Π`: the cell of each low-level variable. `some X_H` means the cell `Π_{X_H}`
  of the high-level variable `X_H`. `none` means the cell `Π_⊥` of forgotten variables. -/
  cell : VL → Option VH
  /-- Every high-level variable has a non-empty cell. -/
  cell_nonempty : ∀ XH, ∃ XL, cell XL = some XH
  /-- The partial map `π_{X_H}` from settings of the cell to values of `X_H`. It is given on whole
  low-level total settings and reads only the cell (`map_local`). `none` means undefined. -/
  map : ∀ XH, TotalSetting ValL → Option (ValH XH)
  /-- `π_{X_H}` reads only the variables in the cell of `X_H`. -/
  map_local : ∀ XH (v w : TotalSetting ValL), (∀ XL, cell XL = some XH → v XL = w XL) →
    map XH v = map XH w
  /-- `π_{X_H}` is surjective. -/
  map_surjective : ∀ XH (x : ValH XH), ∃ v, map XH v = some x

namespace Alignment

variable (A : Alignment ValL ValH)

/-! ## The induced maps (Remark 32) -/

open Classical in
/-- **Equation (5).** The map `τ^π` on total settings: read each cell through its map `π`.
It is defined only when every `π_{X_H}` is defined on the cell's setting. -/
noncomputable def tau (vL : TotalSetting ValL) : Option (TotalSetting ValH) :=
  if h : ∀ XH, (A.map XH vL).isSome then some fun XH ↦ (A.map XH vL).get (h XH) else none

/-- Equation (4): `τ^π(v_L)` is defined and equals `v_H` exactly when every cell map is defined on
`v_L` and gives `v_H`. -/
theorem tau_eq_some {vL : TotalSetting ValL} {vH : TotalSetting ValH} :
    A.tau vL = some vH ↔ ∀ XH, A.map XH vL = some (vH XH) := by
  unfold tau
  split_ifs with h
  · constructor
    · rintro hv XH
      cases hv
      simp
    · intro hv
      congr 1
      funext XH
      simp [hv XH]
  · simp only [false_iff]
    intro hv
    exact h fun XH ↦ by simp [hv XH]

/-- A low-level partial setting **fixes the whole cell** of `X_H`. -/
def FixesCell (xL : PartialSetting ValL) (XH : VH) : Prop :=
  ∀ XL, A.cell XL = some XH → xL XL ≠ none

/-- A low-level partial setting **leaves the cell** of `X_H` **alone**. -/
def AvoidsCell (xL : PartialSetting ValL) (XH : VH) : Prop :=
  ∀ XL, A.cell XL = some XH → xL XL = none

/-- The low-level hard interventions in the domain of `ω^π` (Remark 32): finite, untouched on the
forgotten cell `Π_⊥`, and on each cell either fixing all of it or none of it. On every cell it
fixes, the map `π` must be defined. The paper's union of cells `Π_{X_H}` for `X_H ∈ X_H` is the
union of the cells this intervention fixes. -/
def IsAligned [∀ X, Nonempty (ValL X)] (xL : PartialSetting ValL) : Prop :=
  xL.support.Finite ∧ (∀ XL, A.cell XL = none → xL XL = none) ∧
    ∀ XH, (A.FixesCell xL XH ∨ A.AvoidsCell xL XH) ∧
      (A.FixesCell xL XH → (A.map XH (xL.overwrite fun _ ↦ Classical.arbitrary _)).isSome)

open Classical in
/-- **Equation (4).** The map `ω^π` on hard interventions. An aligned low-level intervention goes
to the high-level intervention that fixes each `X_H` whose cell it fixes, to the value `π_{X_H}`
reads from the cell. The other variables of the cell are irrelevant to `π_{X_H}`, so we fill them
with arbitrary values. -/
noncomputable def interventionMap [∀ X, Nonempty (ValL X)] (xL : PartialSetting ValL) :
    Option (PartialSetting ValH) :=
  if A.IsAligned xL then
    some fun XH ↦
      if A.FixesCell xL XH then A.map XH (xL.overwrite fun _ ↦ Classical.arbitrary _) else none
  else none

/-! ## Definition 33 -/

end Alignment

/-- **Definition 33 (constructive abstraction).** `H` is a constructive abstraction of `L` under
the alignment `A` when the diagram of Definition 25 commutes for the induced maps `τ^π` and `ω^π`:
for every aligned low-level hard intervention `x_L`, translating the solutions of `L_{x_L}` cell
by cell gives exactly the solutions of `H_{ω^π(x_L)}`.

We state the commuting condition on the syntax of hard interventions. When every low-level
variable has two values, this is the commuting condition of Definition 25 for the partial map
on interventionals that `ω^π` defines (`isConstructiveAbstraction_iff`).

This checks only the commuting condition (Equation 3). The other conditions of Definition 25
(intervention algebras, surjectivity of `τ` and `ω`, monotonicity of `ω`) are not part of this
definition. -/
def IsConstructiveAbstraction [∀ X, Nonempty (ValL X)] (L : CausalModel ValL)
    (H : CausalModel ValH) (A : Alignment ValL ValH) : Prop :=
  ∀ xL xH, A.interventionMap xL = some xH → SolutionsCorrespond A.tau L (hard xL) H (hard xH)

namespace Alignment

/-- The domain of `ω^π` on syntax. -/
def alignedDomain [∀ X, Nonempty (ValL X)] (A : Alignment ValL ValH) : Set (PartialSetting ValL) :=
  {xL | (A.interventionMap xL).isSome}

/-- The partial map `ω^π` on interventionals: the hard intervention `x_L` goes to the hard
intervention `ω^π(x_L)`. -/
noncomputable def omega [∀ X, Nonempty (ValL X)] (A : Alignment ValL ValH) :
    Interventional ValL → Option (Interventional ValH) :=
  syntaxMap A.alignedDomain hard fun xL ↦ hard ((A.interventionMap xL).getD 1)

end Alignment

/-- Definition 33 agrees with the commuting condition of Definition 25 for `(τ^π, ω^π)`. -/
theorem isConstructiveAbstraction_iff [∀ X, Nonempty (ValL X)] [∀ X, Nontrivial (ValL X)]
    (L : CausalModel ValL) (H : CausalModel ValH) (A : Alignment ValL ValH) :
    IsConstructiveAbstraction L H A ↔
      ∀ I I', A.omega I = some I' → SolutionsCorrespond A.tau L I H I' := by
  rw [Alignment.omega, commutes_syntaxMap_iff hard_injective.injOn]
  constructor
  · intro h xL hxL
    obtain ⟨xH, hxH⟩ := Option.isSome_iff_exists.1 hxL
    simpa [hxH] using h xL xH hxH
  · intro h xL xH hxH
    have := h xL (by simp [Alignment.alignedDomain, hxH])
    simpa [hxH] using this

/-! ## Elementary alignments (Definitions 36, 37 and 38) -/

namespace Alignment

section Elementary

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)]

/-- **Definition 36 (marginalization).** Forget the variables in `S`. The high-level variables are
the remaining ones, with the same values. Each remaining variable is its own cell and `π` is the
identity; `S` is the forgotten cell `Π_⊥`. -/
noncomputable def marginalization (S : Set V) :
    Alignment Val (fun X : {X // X ∉ S} ↦ Val X.val) where
  cell X := open Classical in if h : X ∈ S then none else some ⟨X, h⟩
  cell_nonempty := fun ⟨X, hX⟩ ↦ ⟨X, by simp [hX]⟩
  map X v := some (v X.val)
  map_local := fun ⟨X, hX⟩ v w h ↦ by
    simp only [Option.some.injEq]
    exact h X (by simp [hX])
  map_surjective := fun ⟨X, hX⟩ x ↦ by
    classical
    exact ⟨fun Y ↦ if h : Y = X then h ▸ x else Classical.arbitrary _, by simp⟩

/-- The values of a merged variable in a variable merge: settings of its cell. -/
abbrev MergedVal {W : Type u'} (p : V → W) (Y : W) : Type (max u v) :=
  ∀ X : {X // p X = Y}, Val X.val

/-- **Definition 37 (variable merge).** Merge the cells of the partition given by `p : V → W` into
single variables. The new variable `Y` takes as values the settings of its cell `p⁻¹(Y)`, and `π`
is the identity. No variable is forgotten. Every cell must be non-empty, so `p` is surjective. -/
noncomputable def variableMerge {W : Type u'} (p : V → W) (hp : Function.Surjective p) :
    Alignment Val (MergedVal (Val := Val) p) where
  cell X := some (p X)
  cell_nonempty Y := let ⟨X, hX⟩ := hp Y; ⟨X, by simp [hX]⟩
  map Y v := some fun X ↦ v X.val
  map_local Y v w h := by
    simp only [Option.some.injEq]
    funext X
    exact h X.val (by simp [X.property])
  map_surjective Y z := by
    classical
    refine ⟨fun X ↦ if h : p X = Y then z ⟨X, h⟩ else Classical.arbitrary _, ?_⟩
    simp only [Option.some.injEq]
    funext X
    simp [X.property]

/-- **Definition 38 (value merge).** Coarsen the values of each variable through a partial
surjective map `δ_X : Val_X → Val*_X`. Each variable is its own cell and nothing is forgotten. -/
noncomputable def valueMerge {Val' : V → Type v'} (δ : ∀ X, Val X → Option (Val' X))
    (hδ : ∀ X (y : Val' X), ∃ x, δ X x = some y) : Alignment Val Val' where
  cell X := some X
  cell_nonempty X := ⟨X, rfl⟩
  map X v := δ X (v X)
  map_local X v w h := by rw [h X rfl]
  map_surjective X y := by
    classical
    obtain ⟨x, hx⟩ := hδ X y
    exact ⟨fun Y ↦ if h : Y = X then h ▸ x else Classical.arbitrary _, by simpa using hx⟩

end Elementary

/-! ## Composition of alignments (Definition 39) -/

section Comp

variable {VM : Type u''} {ValM : VM → Type v''} [∀ X, Nonempty (ValM X)] [∀ X, Nonempty (ValL X)]

open Classical in
/-- Read the middle-level setting off a low-level setting through the cell maps of `A`, for the
middle-level variables in the cell of `Z`. The other middle-level variables get arbitrary values;
`π'_Z` does not read them. Undefined if some cell map of `A` on the cell of `Z` is undefined. -/
noncomputable def middleSetting (A : Alignment ValL ValM) (A' : Alignment ValM ValH) (Z : VH)
    (v : TotalSetting ValL) : Option (TotalSetting ValM) :=
  if h : ∀ Y, A'.cell Y = some Z → (A.map Y v).isSome then
    some fun Y ↦ if hY : A'.cell Y = some Z then (A.map Y v).get (h Y hY) else Classical.arbitrary _
  else none

open Classical in
omit [∀ X, Nonempty (ValL X)] in
/-- When every cell map of the first alignment is defined, the middle setting of Definition 39 is
defined and given by those cell maps. -/
theorem middleSetting_of_defined (A : Alignment ValL ValM) (A' : Alignment ValM ValH) (Z : VH)
    (v : TotalSetting ValL) (h : ∀ Y, A'.cell Y = some Z → (A.map Y v).isSome) :
    middleSetting A A' Z v = some fun Y ↦
      if hY : A'.cell Y = some Z then (A.map Y v).get (h Y hY) else Classical.arbitrary _ := by
  rw [middleSetting, dite_eq_left h]

/-- **Definition 39 (composition of alignments).** First align low to middle with `A`, then middle
to high with `A'`. The cell of `Z` is the union of the `A`-cells of the variables in the
`A'`-cell of `Z`. The forgotten cell collects everything forgotten at either step. The map `π''_Z`
first reads each middle-level variable of the cell of `Z` through `A`, then applies `π'_Z`. -/
noncomputable def comp (A : Alignment ValL ValM) (A' : Alignment ValM ValH) :
    Alignment ValL ValH where
  cell X := (A.cell X).bind A'.cell
  cell_nonempty Z := by
    obtain ⟨Y, hY⟩ := A'.cell_nonempty Z
    obtain ⟨X, hX⟩ := A.cell_nonempty Y
    exact ⟨X, by simp [hX, hY]⟩
  map Z v := (middleSetting A A' Z v).bind (A'.map Z)
  map_local Z v w h := by
    have hcell : ∀ Y, A'.cell Y = some Z → A.map Y v = A.map Y w := by
      intro Y hY
      apply A.map_local
      intro X hX
      exact h X (by simp [hX, hY])
    have : middleSetting A A' Z v = middleSetting A A' Z w := by
      unfold middleSetting
      have hiff : (∀ Y, A'.cell Y = some Z → (A.map Y v).isSome) ↔
          (∀ Y, A'.cell Y = some Z → (A.map Y w).isSome) := by
        constructor <;> intro hh Y hY
        · rw [← hcell Y hY]; exact hh Y hY
        · rw [hcell Y hY]; exact hh Y hY
      by_cases hv : ∀ Y, A'.cell Y = some Z → (A.map Y v).isSome
      · rw [dite_eq_left hv, dite_eq_left (hiff.1 hv)]
        congr 1
        funext Y
        by_cases hY : A'.cell Y = some Z
        · simp only [dite_eq_left hY]
          simp [hcell Y hY]
        · simp only [dite_eq_right hY]
      · rw [dite_eq_right hv, dite_eq_right (fun h ↦ hv (hiff.2 h))]
    rw [this]
  map_surjective Z z := by
    classical
    obtain ⟨m, hm⟩ := A'.map_surjective Z z
    -- choose, for each middle variable, a low-level setting realizing its value
    choose w hw using fun Y ↦ A.map_surjective Y (m Y)
    -- glue the chosen settings cell by cell
    let v : TotalSetting ValL := fun X ↦
      match h : A.cell X with
      | some Y => w Y X
      | none => Classical.arbitrary _
    have hv : ∀ Y, A.map Y v = some (m Y) := by
      intro Y
      rw [← hw Y]
      apply A.map_local
      intro X hX
      simp only [v]
      split
      · next Y' h => rw [hX] at h; cases h; rfl
      · next h => rw [hX] at h; cases h
    refine ⟨v, ?_⟩
    have hdef : ∀ Y, A'.cell Y = some Z → (A.map Y v).isSome := fun Y _ ↦ by simp [hv Y]
    simp only [middleSetting, dite_eq_left hdef, Option.bind_some]
    rw [← hm]
    apply A'.map_local
    intro Y hY
    simp [dite_eq_left hY, hv Y]

end Comp

/-! ## Every alignment decomposes (Proposition 40) -/

section Decompose

variable [∀ X, Nonempty (ValL X)]

/-- The variables that an alignment does not forget. -/
abbrev Kept (A : Alignment ValL ValH) := {X : VL // A.cell X ≠ none}

/-- The high-level variable whose cell a kept variable lies in. -/
def keptCell (A : Alignment ValL ValH) (X : A.Kept) : VH := (A.cell X.val).get
  (Option.isSome_iff_ne_none.2 X.property)

omit [∀ X, Nonempty (ValL X)] in
/-- A kept low-level variable belongs to the cell `keptCell X`. -/
theorem cell_keptCell (A : Alignment ValL ValH) (X : A.Kept) :
    A.cell X.val = some (A.keptCell X) := by simp [keptCell]

omit [∀ X, Nonempty (ValL X)] in
/-- The kept cell of a variable is the cell named by the alignment. -/
theorem keptCell_eq {A : Alignment ValL ValH} {X : VL} {Z : VH} (h : A.cell X = some Z) :
    A.keptCell ⟨X, by simp [h]⟩ = Z := by
  have := A.cell_keptCell ⟨X, by simp [h]⟩
  exact (Option.some_injective _ (h.symm.trans this)).symm

omit [∀ X, Nonempty (ValL X)] in
/-- Every high-level variable has a kept low-level variable in its cell. -/
theorem keptCell_surjective (A : Alignment ValL ValH) : Function.Surjective A.keptCell := by
  intro Z
  obtain ⟨X, hX⟩ := A.cell_nonempty Z
  exact ⟨⟨X, by simp [hX]⟩, keptCell_eq hX⟩

/-- The marginalization step of Proposition 40: forget the cell `Π_⊥`. -/
noncomputable def decomposeMarginal (A : Alignment ValL ValH) :
    Alignment ValL (fun X : {X // X ∉ {X : VL | A.cell X = none}} ↦ ValL X.val) :=
  marginalization {X | A.cell X = none}

/-- The variable-merge step of Proposition 40: merge each remaining cell `Π_{X_H}`. -/
noncomputable def decomposeMerge (A : Alignment ValL ValH) :
    Alignment (fun X : {X // X ∉ {X : VL | A.cell X = none}} ↦ ValL X.val)
      (MergedVal (Val := fun X : {X // X ∉ {X : VL | A.cell X = none}} ↦ ValL X.val)
        A.keptCell) :=
  variableMerge A.keptCell A.keptCell_surjective

open Classical in
/-- Extend a setting of the cell of `Z` (as seen after marginalization and variable merge) to a
low-level total setting, with arbitrary values outside the cell. -/
noncomputable def extendCell (A : Alignment ValL ValH) (Z : VH)
    (z : MergedVal (Val := fun X : {X // X ∉ {X : VL | A.cell X = none}} ↦ ValL X.val)
      A.keptCell Z) : TotalSetting ValL :=
  fun X ↦ if h : A.cell X = some Z then
      z ⟨⟨X, by simp [h]⟩, keptCell_eq h⟩
    else Classical.arbitrary _

/-- The value-merge step of Proposition 40: apply `π_{X_H}` to the merged cell. -/
noncomputable def decomposeValue (A : Alignment ValL ValH) :
    Alignment (MergedVal (Val := fun X : {X // X ∉ {X : VL | A.cell X = none}} ↦ ValL X.val)
        A.keptCell) ValH :=
  valueMerge (fun Z z ↦ A.map Z (A.extendCell Z z)) (by
    intro Z x
    obtain ⟨v, hv⟩ := A.map_surjective Z x
    refine ⟨fun X ↦ v X.val.val, ?_⟩
    rw [← hv]
    apply A.map_local
    intro X hX
    simp [extendCell, hX])

omit [∀ X, Nonempty (ValL X)] in
/-- Two alignments with the same cells and the same cell maps are equal. -/
theorem ext_of_eq {A B : Alignment ValL ValH} (hc : A.cell = B.cell) (hm : A.map = B.map) :
    A = B := by
  cases A; cases B; simp_all

/-- After marginalization and variable merge, the map of the merged cell of `Z` just reads the
low-level variables of that cell. -/
theorem decomposeMarginal_comp_merge_map (A : Alignment ValL ValH) (Z : VH)
    (v : TotalSetting ValL) :
    (A.decomposeMarginal.comp A.decomposeMerge).map Z v =
      some fun X : {X : A.Kept // A.keptCell X = Z} ↦ v X.val.val := by
  classical
  rw [show (A.decomposeMarginal.comp A.decomposeMerge).map Z v =
      (middleSetting A.decomposeMarginal A.decomposeMerge Z v).bind (A.decomposeMerge.map Z)
      from rfl, middleSetting_of_defined _ _ _ _ (fun _ _ ↦ rfl), Option.bind_some,
    show ∀ w, A.decomposeMerge.map Z w =
      some fun X : {X : A.Kept // A.keptCell X = Z} ↦ w X.val from fun _ ↦ rfl,
    Option.some.injEq]
  funext X
  rw [dite_eq_left (show A.decomposeMerge.cell X.val = some Z from congrArg some X.property)]
  rfl

/-- The value inside `some a` is `a`, stated for any proof that the option is defined. -/
theorem get_of_eq_some' {α : Type*} {o : Option α} {a : α} (h : o = some a) (hs : o.isSome) :
    o.get hs = a := by
  subst h; rfl

/-- **Proposition 40.** Every alignment is the composition of a marginalization (forget `Π_⊥`),
a variable merge (merge each cell `Π_{X_H}`) and a value merge (apply `π_{X_H}`). -/
theorem decompose (A : Alignment ValL ValH) :
    (A.decomposeMarginal.comp A.decomposeMerge).comp A.decomposeValue = A := by
  classical
  apply ext_of_eq
  · funext X
    simp only [comp, decomposeMarginal, decomposeMerge, decomposeValue, marginalization,
      variableMerge, valueMerge]
    by_cases h : A.cell X = none
    · simp [h]
    · simp only [Set.mem_ofPred_eq, h, dite_false, Option.bind_some]
      exact (A.cell_keptCell ⟨X, h⟩).symm
  · funext Z v
    have hdef : ∀ Y, A.decomposeValue.cell Y = some Z →
        ((A.decomposeMarginal.comp A.decomposeMerge).map Y v).isSome := by
      intro Y _; simp [decomposeMarginal_comp_merge_map]
    change (middleSetting _ _ Z v).bind _ = _
    rw [middleSetting_of_defined _ _ _ _ hdef, Option.bind_some]
    change A.map Z (A.extendCell Z _) = A.map Z v
    apply A.map_local
    intro X hX
    rw [extendCell, dite_eq_left hX]
    beta_reduce
    rw [dite_eq_left (show A.decomposeValue.cell Z = some Z from rfl),
      get_of_eq_some' (decomposeMarginal_comp_merge_map A Z v)]

end Decompose

end Alignment

end CausalAbstraction
