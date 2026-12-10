import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.ConstructiveAbstraction

/-!
# Constructive abstraction with every condition of Definition 25 (Geiger et al., Definition 33)

Definition 33 says that `H` is a constructive abstraction of `L` under an alignment when `H` is an
exact transformation of `L` under the induced maps `(τ^π, ω^π)`. An exact transformation
(Definition 25) asks for more than the commuting diagram of Equation (3).

* The interventions on both sides form intervention algebras. Here they are the hard
  interventions `Φ_L` and `Φ_H`.
* `τ^π` is surjective onto the high-level total settings.
* `ω^π` is surjective onto `Φ_H`.
* `ω^π` preserves the order of Definition 24.

`IsConstructiveAbstraction` in `ConstructiveAbstraction.lean` keeps only Equation (3). This file
defines the full notion, `IsFullConstructiveAbstraction`, and works out how the two relate.

Three of the extra conditions hold for every alignment. The map `τ^π` is surjective because the
cells are disjoint and each cell map is surjective, so settings can be glued cell by cell
(`Alignment.tau_surjective`). The map `ω^π` is monotone because a larger low-level intervention
fixes the same cells to the same values (`Alignment.omega_monotone`). Hard interventions form
intervention algebras once every variable has at least two values
(`isInterventionAlgebra_mrange`).

The fourth condition is not automatic. A low-level hard intervention fixes finitely many
variables, so it can never fix an infinite cell. Then no high-level intervention on that cell's
variable lies in the range of `ω^π`. So `ω^π` is surjective exactly when every cell is finite
(`Alignment.omega_surjective`, `Alignment.cell_finite_of_omega_surjective`).

The upshot (`isFullConstructiveAbstraction_iff`): when every variable has at least two values, the
full Definition 33 is Equation (3) on aligned interventions plus finiteness of every cell.

## Main declarations

* `IsFullConstructiveAbstraction`: Definition 33 with every condition of Definition 25.
* `Alignment.tau_surjective`, `Alignment.omega_monotone`, `Alignment.omega_maps_into`: conditions
  that every alignment meets.
* `Alignment.omega_surjective`, `Alignment.cell_finite_of_omega_surjective`: `ω^π` is surjective
  exactly when every cell is finite.
* `IsFullConstructiveAbstraction.isConstructiveAbstraction`: the full notion implies Equation (3).
* `IsConstructiveAbstraction.isFull`: Equation (3) and finite cells imply the full notion.
* `isFullConstructiveAbstraction_iff`: the full notion is exactly Equation (3) plus finite cells.
-/

namespace CausalAbstraction

universe u u'

namespace Alignment

section Conditions

variable {VL : Type*} {ValL : VL → Type*} {VH : Type*} {ValH : VH → Type*}
  (A : Alignment ValL ValH)

/-! ## `τ^π` is surjective -/

open Classical in
/-- Glue low-level settings cell by cell: on the cell of `X_H` take the values of `w X_H`, and on
the forgotten cell take arbitrary values. -/
noncomputable def glue [∀ X, Nonempty (ValL X)] (w : VH → TotalSetting ValL) :
    TotalSetting ValL :=
  fun XL ↦ (A.cell XL).elim (Classical.arbitrary _) fun XH ↦ w XH XL

/-- On the cell of `X_H`, the glued setting has the values of `w X_H`. -/
theorem glue_of_cell [∀ X, Nonempty (ValL X)] (w : VH → TotalSetting ValL) {XL : VL} {XH : VH}
    (h : A.cell XL = some XH) : A.glue w XL = w XH XL := by
  simp [glue, h]

/-- The cell map of `X_H` reads the glued setting as it reads `w X_H`. -/
theorem map_glue [∀ X, Nonempty (ValL X)] (w : VH → TotalSetting ValL) (XH : VH) :
    A.map XH (A.glue w) = A.map XH (w XH) :=
  A.map_local XH _ _ fun _ h ↦ A.glue_of_cell w h

/-- **`τ^π` is surjective** (a condition of Definition 25 that every alignment meets). For each
high-level variable pick a low-level setting that its cell map reads correctly, then glue these
settings cell by cell. -/
theorem tau_surjective [∀ X, Nonempty (ValL X)] (vH : TotalSetting ValH) :
    ∃ vL, A.tau vL = some vH := by
  choose w hw using fun XH ↦ A.map_surjective XH (vH XH)
  exact ⟨A.glue w, A.tau_eq_some.2 fun XH ↦ by rw [map_glue, hw]⟩

/-! ## `ω^π` on syntax -/

variable [∀ X, Nonempty (ValL X)]

/-- If `ω^π(x_L) = x_H`, then `x_L` is aligned, and `x_H` fixes `X_H` to the cell map's reading
exactly when `x_L` fixes the whole cell of `X_H`. -/
theorem interventionMap_eq_some {xL : PartialSetting ValL} {xH : PartialSetting ValH}
    (h : A.interventionMap xL = some xH) :
    A.IsAligned xL ∧ ∀ XH, xH XH = open Classical in
      if A.FixesCell xL XH then A.map XH (xL.overwrite fun _ ↦ Classical.arbitrary _)
      else none := by
  classical
  unfold interventionMap at h
  split_ifs at h with hal
  cases h
  exact ⟨hal, fun XH ↦ by congr⟩

omit [∀ X, Nonempty (ValL X)] in
/-- If `x_L` fixes the cell of `X_H`, then `x_L` fixes some low-level variable. -/
theorem exists_mem_support_of_fixesCell {xL : PartialSetting ValL} {XH : VH}
    (h : A.FixesCell xL XH) : ∃ XL ∈ xL.support, A.cell XL = some XH := by
  obtain ⟨XL, hXL⟩ := A.cell_nonempty XH
  exact ⟨XL, PartialSetting.mem_support.2 (h XL hXL), hXL⟩

/-- `ω^π` sends a finite low-level intervention to a finite high-level one: each fixed high-level
variable has a fixed low-level variable in its cell, and the cells are disjoint. -/
theorem interventionMap_support_finite {xL : PartialSetting ValL} {xH : PartialSetting ValH}
    (h : A.interventionMap xL = some xH) : xH.support.Finite := by
  classical
  obtain ⟨hal, hxH⟩ := A.interventionMap_eq_some h
  have hsub : xH.support ⊆ Option.some ⁻¹' (A.cell '' xL.support) := by
    intro XH hXH
    rw [PartialSetting.mem_support, hxH XH] at hXH
    have hfix : A.FixesCell xL XH := by
      by_contra hn
      exact hXH (by rw [ite_eq_right hn])
    obtain ⟨XL, hXL, hcell⟩ := A.exists_mem_support_of_fixesCell hfix
    exact ⟨XL, hXL, hcell⟩
  exact ((hal.1.image A.cell).preimage (Option.some_injective _).injOn).subset hsub

/-- **`ω^π` is monotone on syntax.** If `y_L` extends `x_L`, then `ω^π(y_L)` extends `ω^π(x_L)`:
`y_L` fixes every cell that `x_L` fixes, to the same values, so each cell map reads the same
high-level value. -/
theorem interventionMap_mono {xL yL : PartialSetting ValL} {xH yH : PartialSetting ValH}
    (hx : A.interventionMap xL = some xH) (hy : A.interventionMap yL = some yH)
    (hle : ∀ X x, xL X = some x → yL X = some x) :
    ∀ XH h, xH XH = some h → yH XH = some h := by
  classical
  obtain ⟨-, hxH⟩ := A.interventionMap_eq_some hx
  obtain ⟨-, hyH⟩ := A.interventionMap_eq_some hy
  intro XH h hh
  rw [hxH XH] at hh
  split_ifs at hh with hfix
  -- `y_L` agrees with `x_L` on the whole cell of `X_H`
  have hagree : ∀ XL, A.cell XL = some XH → yL XL = xL XL := by
    intro XL hXL
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hfix XL hXL)
    rw [hx, hle XL x hx]
  have hyfix : A.FixesCell yL XH := fun XL hXL ↦ by rw [hagree XL hXL]; exact hfix XL hXL
  rw [hyH XH, ite_eq_left hyfix, ← hh]
  apply A.map_local
  intro XL hXL
  simp only [PartialSetting.overwrite, hagree XL hXL]

/-! ## `ω^π` on interventionals -/

-- `hardAlgebra` needs the variables and values of each signature in one universe.
variable {VL : Type u} {ValL : VL → Type u} {VH : Type u'} {ValH : VH → Type u'}
  [∀ X, Nonempty (ValL X)] (A : Alignment ValL ValH)

/-- Every value of `ω^π` comes from an aligned low-level hard intervention `x_L` and is the hard
intervention `ω^π(x_L)`. -/
theorem omega_eq_some {I : Interventional ValL} {I' : Interventional ValH}
    (h : A.omega I = some I') :
    ∃ xL xH, A.interventionMap xL = some xH ∧ hard xL = I ∧ hard xH = I' := by
  obtain ⟨xL, hxL, rfl, rfl⟩ := syntaxMap_eq_some h
  obtain ⟨xH, hxH⟩ := Option.isSome_iff_exists.1 hxL
  exact ⟨xL, xH, hxH, rfl, by simp [hxH]⟩

/-- On an aligned low-level hard intervention, `ω^π` gives the hard intervention `ω^π(x_L)`. -/
theorem omega_hard [∀ X, Nontrivial (ValL X)] {xL : PartialSetting ValL}
    {xH : PartialSetting ValH} (h : A.interventionMap xL = some xH) :
    A.omega (hard xL) = some (hard xH) := by
  have hdom : xL ∈ A.alignedDomain := by simp [alignedDomain, h]
  rw [omega, syntaxMap_realize hard_injective.injOn hdom, h, Option.getD_some]

/-- **`ω^π` maps `Φ_L` into `Φ_H`** (a condition of Definition 25 that every alignment meets). -/
theorem omega_maps_into {I : Interventional ValL} {I' : Interventional ValH}
    (h : A.omega I = some I') : I ∈ hardAlgebra ValL ∧ I' ∈ hardAlgebra ValH := by
  obtain ⟨xL, xH, hx, rfl, rfl⟩ := A.omega_eq_some h
  have hfinL : xL.support.Finite := (A.interventionMap_eq_some hx).1.1
  exact ⟨Submonoid.mem_toSubsemigroup.2 (MonoidHom.mem_mrange.2 ⟨⟨xL, hfinL⟩, rfl⟩),
    Submonoid.mem_toSubsemigroup.2
      (MonoidHom.mem_mrange.2 ⟨⟨xH, A.interventionMap_support_finite hx⟩, rfl⟩)⟩

/-- **`ω^π` is monotone** (a condition of Definition 25 that every alignment meets, once every
low-level variable has at least two values). -/
theorem omega_monotone [∀ X, Nontrivial (ValL X)] {I J : Interventional ValL}
    {I' J' : Interventional ValH} (hI : A.omega I = some I') (hJ : A.omega J = some J')
    (hle : InterventionLE I J) : InterventionLE I' J' := by
  obtain ⟨xL, xH, hx, rfl, rfl⟩ := A.omega_eq_some hI
  obtain ⟨yL, yH, hy, rfl, rfl⟩ := A.omega_eq_some hJ
  unfold InterventionLE at hle ⊢
  rw [hard_mul] at hle ⊢
  -- read the order on interventionals as the order on syntax
  have hsyntax : InterventionLE xL yL := hard_injective hle
  rw [PartialSetting.interventionLE_iff] at hsyntax
  exact congrArg hard
    ((PartialSetting.interventionLE_iff xH yH).2 (A.interventionMap_mono hx hy hsyntax))

/-! ## `ω^π` is surjective exactly when every cell is finite -/

open Classical in
/-- A low-level hard intervention that `ω^π` sends to `x_H`: on the cell of each variable that
`x_H` fixes, copy a low-level setting `w X_H` that the cell map reads as the fixed value. -/
noncomputable def preimage (w : VH → TotalSetting ValL) (xH : PartialSetting ValH) :
    PartialSetting ValL :=
  fun XL ↦ (A.cell XL).bind fun XH ↦ (xH XH).map fun _ ↦ w XH XL

omit [∀ X, Nonempty (ValL X)] in
/-- On the cell of `X_H`, the preimage fixes values exactly when `x_H` fixes `X_H`. -/
theorem preimage_of_cell (w : VH → TotalSetting ValL) (xH : PartialSetting ValH) {XL : VL}
    {XH : VH} (h : A.cell XL = some XH) :
    A.preimage w xH XL = (xH XH).map fun _ ↦ w XH XL := by
  simp [preimage, h]

/-- If every cell is finite and `w` reads correctly, the preimage is aligned and `ω^π` sends it to
`x_H`. -/
theorem interventionMap_preimage (hfin : ∀ XH, {XL | A.cell XL = some XH}.Finite)
    (w : VH → TotalSetting ValL) {xH : PartialSetting ValH} (hxH : xH.support.Finite)
    (hw : ∀ XH h, xH XH = some h → A.map XH (w XH) = some h) :
    A.interventionMap (A.preimage w xH) = some xH := by
  classical
  -- the cells of the fixed high-level variables are fixed whole, and the others are untouched
  have hfix : ∀ XH, xH XH ≠ none → A.FixesCell (A.preimage w xH) XH := fun XH hXH XL hXL ↦ by
    rw [A.preimage_of_cell w xH hXL]; simpa using hXH
  have havoid : ∀ XH, xH XH = none → A.AvoidsCell (A.preimage w xH) XH := fun XH hXH XL hXL ↦ by
    rw [A.preimage_of_cell w xH hXL, hXH, Option.map_none]
  have hread : ∀ XH h, xH XH = some h →
      A.map XH ((A.preimage w xH).overwrite fun _ ↦ Classical.arbitrary _) = some h := by
    intro XH h hh
    rw [← hw XH h hh]
    apply A.map_local
    intro XL hXL
    simp [PartialSetting.overwrite, A.preimage_of_cell w xH hXL, hh]
  have hsupp : (A.preimage w xH).support ⊆ ⋃ XH ∈ xH.support, {XL | A.cell XL = some XH} := by
    intro XL hXL
    rw [PartialSetting.mem_support] at hXL
    cases hc : A.cell XL with
    | none => simp [preimage, hc] at hXL
    | some XH =>
      rw [A.preimage_of_cell w xH hc] at hXL
      exact Set.mem_biUnion (PartialSetting.mem_support.2 fun h ↦ hXL (by simp [h])) hc
  -- a cell is never fixed whole when it is untouched, since cells are non-empty
  have hnot : ∀ XH, xH XH = none → ¬ A.FixesCell (A.preimage w xH) XH := fun XH hXH hf ↦ by
    obtain ⟨XL, hXL⟩ := A.cell_nonempty XH
    exact hf XL hXL (havoid XH hXH XL hXL)
  have hal : A.IsAligned (A.preimage w xH) := by
    refine ⟨(hxH.biUnion fun XH _ ↦ hfin XH).subset hsupp, fun XL hXL ↦ by simp [preimage,
      hXL], fun XH ↦ ⟨?_, fun hf ↦ ?_⟩⟩
    · cases hh : xH XH with
      | none => exact Or.inr (havoid XH hh)
      | some h => exact Or.inl (hfix XH (by simp [hh]))
    · cases hh : xH XH with
      | none => exact absurd hf (hnot XH hh)
      | some h => simp [hread XH h hh]
  rw [interventionMap, ite_eq_left hal]
  congr 1
  funext XH
  cases hh : xH XH with
  | none => rw [ite_eq_right (hnot XH hh)]
  | some h => rw [ite_eq_left (hfix XH (by simp [hh])), hread XH h hh]

/-- **`ω^π` is surjective onto `Φ_H` when every cell is finite.** For a finite high-level hard
intervention, fix each of its cells to a low-level setting that the cell map reads as the wanted
value. -/
theorem omega_surjective [∀ X, Nontrivial (ValL X)]
    (hfin : ∀ XH, {XL | A.cell XL = some XH}.Finite) :
    ∀ I' ∈ hardAlgebra ValH, ∃ I, A.omega I = some I' := by
  intro I' hI'
  obtain ⟨⟨xH, hxH⟩, rfl⟩ := MonoidHom.mem_mrange.1 (Submonoid.mem_toSubsemigroup.1 hI')
  -- a low-level setting for each high-level variable that its cell map reads correctly
  have hpick : ∀ XH, ∃ w : TotalSetting ValL, ∀ h, xH XH = some h → A.map XH w = some h := by
    intro XH
    cases hh : xH XH with
    | none => exact ⟨fun _ ↦ Classical.arbitrary _, fun _ h ↦ by cases h⟩
    | some h =>
      obtain ⟨w, hw⟩ := A.map_surjective XH h
      exact ⟨w, fun h' hh' ↦ by cases hh'; exact hw⟩
  choose w hw using hpick
  exact ⟨_, A.omega_hard (A.interventionMap_preimage hfin w hxH hw)⟩

/-- **Surjectivity of `ω^π` forces finite cells.** If every high-level hard intervention is in the
range of `ω^π`, then every cell is finite: the atomic intervention on `X_H` must come from a
low-level hard intervention, which fixes the whole cell of `X_H` and only finitely many
variables. -/
theorem cell_finite_of_omega_surjective [∀ X, Nonempty (ValH X)] [∀ X, Nontrivial (ValH X)]
    (hsurj : ∀ I' ∈ hardAlgebra ValH, ∃ I, A.omega I = some I') (XH : VH) :
    {XL | A.cell XL = some XH}.Finite := by
  classical
  let h : ValH XH := Classical.arbitrary _
  have hmem : hard (PartialSetting.single XH h) ∈ hardAlgebra ValH :=
    Submonoid.mem_toSubsemigroup.2
      (MonoidHom.mem_mrange.2 ⟨HardIntervention.atom XH h, rfl⟩)
  obtain ⟨I, hI⟩ := hsurj _ hmem
  obtain ⟨xL, xH, hx, -, hxH⟩ := A.omega_eq_some hI
  obtain ⟨hal, hval⟩ := A.interventionMap_eq_some hx
  -- `ω^π(x_L)` fixes `X_H`, so `x_L` fixes its whole cell
  have hfixH : xH XH = some h := by rw [hard_injective hxH]; simp
  have hfix : A.FixesCell xL XH := by
    by_contra hn
    rw [hval XH, ite_eq_right hn] at hfixH
    cases hfixH
  exact hal.1.subset fun XL hXL ↦ PartialSetting.mem_support.2 (hfix XL hXL)

end Conditions

end Alignment

/-! ## Definition 33 in full -/

section Full

variable {VL : Type u} {ValL : VL → Type u} {VH : Type u'} {ValH : VH → Type u'}
  [∀ X, Nonempty (ValL X)]

/-- **Definition 33 (constructive abstraction), with every condition of Definition 25.** `H` is an
exact transformation of `L` under the maps `(τ^π, ω^π)` induced by the alignment, with the hard
interventions `Φ_L` and `Φ_H` as intervention algebras. Compare `IsConstructiveAbstraction`,
which keeps only Equation (3). -/
def IsFullConstructiveAbstraction (L : CausalModel ValL) (H : CausalModel ValH)
    (A : Alignment ValL ValH) : Prop :=
  IsExactTransformation L H (hardAlgebra ValL) (hardAlgebra ValH) A.tau A.omega

/-- The full Definition 33 implies the commuting condition alone. -/
theorem IsFullConstructiveAbstraction.isConstructiveAbstraction [∀ X, Nontrivial (ValL X)]
    {L : CausalModel ValL} {H : CausalModel ValH} {A : Alignment ValL ValH}
    (h : IsFullConstructiveAbstraction L H A) : IsConstructiveAbstraction L H A :=
  (isConstructiveAbstraction_iff L H A).2 h.commutes

/-- Under the full Definition 33 every cell is finite. -/
theorem IsFullConstructiveAbstraction.cell_finite [∀ X, Nonempty (ValH X)]
    [∀ X, Nontrivial (ValH X)] {L : CausalModel ValL} {H : CausalModel ValH}
    {A : Alignment ValL ValH} (h : IsFullConstructiveAbstraction L H A) (XH : VH) :
    {XL | A.cell XL = some XH}.Finite :=
  A.cell_finite_of_omega_surjective h.ω_surjective XH

/-- **How the two readings of Definition 33 relate.** When every variable has at least two values
and every cell is finite, the commuting condition alone gives the full definition: the other
conditions of Definition 25 hold for every such alignment. -/
theorem IsConstructiveAbstraction.isFull [∀ X, Nontrivial (ValL X)] [∀ X, Nontrivial (ValH X)]
    {L : CausalModel ValL} {H : CausalModel ValH} {A : Alignment ValL ValH}
    (h : IsConstructiveAbstraction L H A) (hfin : ∀ XH, {XL | A.cell XL = some XH}.Finite) :
    IsFullConstructiveAbstraction L H A where
  source_algebra := isInterventionAlgebra_mrange _ fun _ _ e ↦ Subtype.ext (hard_injective e)
  target_algebra := isInterventionAlgebra_mrange _ fun _ _ e ↦ Subtype.ext (hard_injective e)
  maps_into _ _ hI := A.omega_maps_into hI
  τ_surjective := A.tau_surjective
  ω_surjective := A.omega_surjective hfin
  ω_monotone _ _ _ _ hI hJ hle := A.omega_monotone hI hJ hle
  commutes := (isConstructiveAbstraction_iff L H A).1 h

/-- **Definition 33 in full is Equation (3) plus finite cells**, when every variable has two
values. -/
theorem isFullConstructiveAbstraction_iff [∀ X, Nontrivial (ValL X)] [∀ X, Nonempty (ValH X)]
    [∀ X, Nontrivial (ValH X)] (L : CausalModel ValL) (H : CausalModel ValH)
    (A : Alignment ValL ValH) :
    IsFullConstructiveAbstraction L H A ↔
      IsConstructiveAbstraction L H A ∧ ∀ XH, {XL | A.cell XL = some XH}.Finite :=
  ⟨fun h ↦ ⟨h.isConstructiveAbstraction, h.cell_finite⟩, fun h ↦ h.1.isFull h.2⟩

end Full

end CausalAbstraction
