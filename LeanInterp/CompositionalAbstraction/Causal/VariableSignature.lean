import LeanInterp.CompositionalAbstraction.Causal.ConstructiveConverse

/-!
# Disjoint variable alignments as downward abstractions (Lorenz and Tull, Remark 20)

Remark 20 reads a disjoint variable alignment (Definition 19) as a downward abstraction between
very simple models of queries. The types are lists of variables. For each list `S` without
repeats there is one query `Q_S : S → S`, and it is answered by the identity. We write `V*` for
this signature.

A downward abstraction `(V_L, V_L*) ⇄ (V_H, V_H*)` whose map on types is monoidal sends `X` to a
list `c X`. It must send the query on the list of all high-level variables to a query, whose
type has no repeats. That type is the concatenation of the cells `c X`. So the cells are disjoint
and have no repeats (App. A, proof of Remark 20). This is the same argument as in the converse of
Theorem 25 (`Causal/ConstructiveConverse.lean`).

The file ends with a small example that meets every hypothesis of the converse of Theorem 25 and
of Remark 20, so those results are not vacuous.

## Main declarations

* `varListSignature`, `varListModel`: the signature `V*` and its model by identities.
* `remark20_cells_nodup`, `remark20_cells_disjoint`, `remark20_cellAlignment`: from a downward
  abstraction with monoidal type map to a disjoint cell alignment.
* `VariableAlignment.ListCells.toVarDownward`: from a disjoint variable alignment with list cells
  to a downward abstraction.
* `Example`: the copy model, aligned to itself by negation.

## Hypotheses beyond the paper

* The type map is `T ↦ T.flatMap c` (`hmon`), the paper's "monoidal functor".
* The high-level variables are listed without repeats in one list (`hall`, `hnd`).
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction

universe u

/-! ## The signature `V*` -/

/-- **The signature `V*`** (Remark 20). Types are lists of variables. There is one query
`Q_S : S → T` exactly when `S = T` and `S` has no repeats. -/
abbrev varListSignature (V : Type u) : QuerySignature where
  Ty := List V
  Query S T := PLift (S = T ∧ S.Nodup)

/-- **The model of `V*`** in the category of functions (Remark 20). A list is answered by the
settings of its members, and each query `Q_S` by the identity of `⟦S⟧`. -/
def varListModel {V : Type u} (Val : V → Type u) : QueryModel (varListSignature V) (Type u) where
  obj T := Setting Val {v | v ∈ T}
  sem {_ T} q := TypeCat.ofHom (Setting.restrict fun v (hv : v ∈ T) ↦ q.down.1 ▸ hv)

/-- The query `Q_S` is answered by the identity: `|Q_S| = id_S`. -/
theorem varListModel_sem {V : Type u} (Val : V → Type u) {S : List V} (h : S.Nodup) :
    (varListModel Val).sem (⟨rfl, h⟩ : (varListSignature V).Query S S) = 𝟙 _ :=
  rfl

/-! ## Remark 20: the cells of a monoidal downward abstraction are disjoint -/

section Converse

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  (D : DownwardAbstraction (varListModel ValL) (varListModel ValH)) {c : VH → List VL}
  (hmon : ∀ T, D.typeMap T = T.flatMap c) {all : List VH} (hall : ∀ X, X ∈ all)
  (hnd : all.Nodup)

include hmon hnd in
/-- The query on the list of all high-level variables goes to a query, whose type has no repeats.
That type is the concatenation of all cells (App. A, proof of Remark 20). -/
theorem remark20_nodup_flatMap : (all.flatMap c).Nodup := by
  have h := (D.queryMap (⟨rfl, hnd⟩ : (varListSignature VH).Query all all)).down.2
  rwa [hmon] at h

include hmon hall hnd in
/-- **Remark 20: no cell repeats a variable.** -/
theorem remark20_cells_nodup (X : VH) : (c X).Nodup :=
  (List.nodup_flatMap.1 (remark20_nodup_flatMap D hmon hnd)).1 X (hall X)

include hmon hall hnd in
/-- **Remark 20: the cells are disjoint.** -/
theorem remark20_cells_disjoint (X Y : VH) (hXY : X ≠ Y) : (c X).Disjoint (c Y) := by
  have hp := (List.nodup_flatMap.1 (remark20_nodup_flatMap D hmon hnd)).2
  have : Std.Symm (Function.onFun List.Disjoint c) := ⟨fun _ _ h ↦ List.Disjoint.symm h⟩
  exact hp.forall (hall X) (hall Y) hXY

include hmon in
/-- The image `π([X])` of a one-element list is the cell `c X`. -/
theorem remark20_typeMap_singleton (X : VH) : {y | y ∈ D.typeMap [X]} = {y | y ∈ c X} := by
  rw [hmon, List.flatMap_singleton]

/-- The map `τ_X : ⟦c X⟧ → ⟦X⟧` read off `τ_{[X]}`. -/
def remark20Tau (X : VH) (w : Setting ValL {y | y ∈ c X}) : ValH X :=
  D.tau [X] (w.restrict (remark20_typeMap_singleton D hmon X).subset)
    ⟨X, List.mem_singleton_self X⟩

/-- Each `τ_X` is surjective, because `τ_{[X]}` is epic. -/
theorem remark20Tau_surjective (X : VH) : Function.Surjective (remark20Tau D hmon X) :=
  (surjective_read_singleton ((types_epi_iff _).1 (D.tau_epi [X]))).comp
    (Setting.restrict_surjective_of_eq (remark20_typeMap_singleton D hmon X))

include hall hnd in
/-- **Remark 20, converse.** A downward abstraction `(V_L, V_L*) ⇄ (V_H, V_H*)` with monoidal
type map is a disjoint variable alignment, without the conditions on inputs and outputs. The cell
of `X` is `c X` and `τ_X` is read off `τ_{[X]}`. -/
noncomputable def remark20_cellAlignment : CellAlignment ValL ValH :=
  CellAlignment.ofLists (remark20_cells_disjoint D hmon hall hnd) (remark20Tau D hmon)
    (remark20Tau_surjective D hmon)

/-- In the alignment of Remark 20, `X` owns `y` exactly when `y` lies in `c X`. -/
theorem remark20_cellAlignment_cell {y : VL} {X : VH} :
    (remark20_cellAlignment D hmon hall hnd).cell y = some X ↔ y ∈ c X :=
  listOwner_eq_some_iff (remark20_cells_disjoint D hmon hall hnd)

end Converse

/-! ## Remark 20, forward direction -/

namespace VariableAlignment.ListCells

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  {L : OpenModel ValL} {H : OpenModel ValH} {A : VariableAlignment L H} (C : A.ListCells)

/-- **Remark 20, forward direction.** A disjoint variable alignment with list cells is a downward
abstraction `(V_L, V_L*) ⇄ (V_H, V_H*)`. A list `T` goes to `T.flatMap c`, the query `Q_S` goes
to `Q_{π(S)}`, and `τ_T` reads each member of `T` off its own cell. -/
noncomputable def toVarDownward : DownwardAbstraction (varListModel ValL) (varListModel ValH) where
  typeMap T := T.flatMap C.cells
  tau T := TypeCat.ofHom (C.tauList T)
  tau_epi T := (types_epi_iff _).2 (C.tauList_surjective T)
  tau_deterministic _ := inferInstance
  queryMap q := ⟨by rw [q.down.1], C.nodup_flatMap q.down.2⟩
  consistent q := by
    obtain ⟨⟨rfl, -⟩⟩ := q
    rfl

/-- The type map of `toVarDownward` is monoidal. -/
theorem toVarDownward_typeMap (T : List VH) : C.toVarDownward.typeMap T = T.flatMap C.cells :=
  rfl

end VariableAlignment.ListCells

/-! ## A sanity example -/

namespace Example

open OpenModel

/-- Boolean values for the two variables `false` and `true`. -/
abbrev Val : Bool → Type := fun _ ↦ Bool

/-- The evaluation order of the copy model: `false` comes before `true`. -/
theorem copyOrder_wf : WellFounded fun Y X : Bool ↦ Y = false ∧ X = true := by
  have h0 : Acc (fun Y X : Bool ↦ Y = false ∧ X = true) false :=
    ⟨_, fun _ h ↦ (Bool.false_ne_true h.2).elim⟩
  exact ⟨fun _ ↦ ⟨_, fun _ h ↦ h.1 ▸ h0⟩⟩

/-- **The copy model.** The variable `false` is the input, and the variable `true` copies it and
is the output. -/
def copyModel : OpenModel Val where
  model := ⟨fun X v ↦ bif X then v false else false⟩
  inputs := {false}
  outputs := {true}
  recursive := ⟨_, copyOrder_wf, fun X v w h ↦ by
    cases X
    · rfl
    · exact h false ⟨rfl, rfl⟩⟩

/-- **The negation alignment** of the copy model with itself. Each variable is its own cell, and
`τ` negates the value. -/
def notAlignment : VariableAlignment copyModel copyModel where
  cell y := some y
  tau X w := !(w ⟨X, rfl⟩)
  tau_surjective _ b := ⟨fun _ ↦ !b, Bool.not_not b⟩
  inputs_eq y := ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨_, hX, e⟩ ↦ Option.some_injective _ e ▸ hX⟩
  outputs_sub _ _ e hX := Option.some_injective _ e ▸ hX

/-- In a run of the copy model where `true` is not fixed, `true` copies `false`. -/
theorem copyModel_run_copy {x : PartialSetting Val} (h : x true = none) :
    copyModel.run x true = copyModel.run x false :=
  copyModel.run_eq_mech h

/-- The negation alignment is a constructive abstraction (Definition 24). Negation commutes with
copying, whether the output is fixed or computed. -/
theorem notAlignment_isConstructive : notAlignment.IsConstructive := by
  refine ⟨fun X hX ↦ ?_, fun S hS i s ↦ ?_⟩
  · cases X
    · exact absurd rfl hX
    · rfl
  funext ⟨X, hX⟩
  obtain rfl : X = true := hX
  change (!(copyModel.run _ true)) = copyModel.run _ true
  have hin : false ∈ notAlignment.cellSet copyModel.inputs := ⟨false, rfl, rfl⟩
  have hfS : false ∉ S := fun h ↦ hS h rfl
  have hfS' : false ∉ notAlignment.cellSet S :=
    fun ⟨_, h, e⟩ ↦ hfS (Option.some_injective _ e ▸ h)
  by_cases hT : true ∈ S
  · have hT' : true ∈ notAlignment.cellSet S := ⟨true, hT, rfl⟩
    rw [copyModel.run_eq_of_fix (fix_mul_fix_of_mem_right _ _ hT'),
      copyModel.run_eq_of_fix (fix_mul_fix_of_mem_right _ _ hT)]
    rfl
  · have hT' : true ∉ notAlignment.cellSet S :=
      fun ⟨_, h, e⟩ ↦ hT (Option.some_injective _ e ▸ h)
    have hTin : true ∉ notAlignment.cellSet copyModel.inputs :=
      fun ⟨_, h, e⟩ ↦ Bool.false_ne_true ((Option.some_injective _ e).trans h).symm
    have hTH : true ∉ copyModel.inputs :=
      fun h ↦ Bool.false_ne_true (Set.mem_singleton_iff.1 h).symm
    rw [copyModel_run_copy (fix_mul_fix_of_not_mem _ _ hTin hT'),
      copyModel_run_copy (fix_mul_fix_of_not_mem _ _ hTH hT),
      copyModel.run_eq_of_fix (fix_mul_fix_of_mem_left _ _ hin hfS'),
      copyModel.run_eq_of_fix (fix_mul_fix_of_mem_left _ _ (rfl : false ∈ copyModel.inputs) hfS)]
    rfl

/-- The cells of the negation alignment as one-element lists. -/
def listCells : notAlignment.ListCells where
  cells X := [X]
  mem_cells _ _ := List.mem_singleton.trans Option.some_inj.symm
  nodup_cells X := List.nodup_singleton X

/-- The high-level variables of the copy model, listed. -/
def enumeration : copyModel.Enumeration where
  inList := [false]
  nonList := [true]
  outList := [true]
  mem_inList _ := List.mem_singleton
  mem_nonList X := by cases X <;> simp [copyModel]
  mem_outList _ := List.mem_singleton
  nodup_inputs := by decide
  nodup_outputs := List.nodup_singleton true

/-- The downward abstraction between the Do-query models on lists, from Theorem 25 on lists. -/
noncomputable def downward : ParamDownwardAbstraction copyModel.doListModel copyModel.doListModel :=
  listCells.toListDownward notAlignment_isConstructive

/-- **The hypotheses of the converse of Theorem 25 hold**: the type map and `τ` are monoidal, and
the high-level non-inputs are outputs. -/
theorem converse_hypotheses :
    (∀ T, downward.typeMap T = T.flatMap listCells.cells) ∧
      TauMonoidal downward (listCells.toListDownward_typeMap notAlignment_isConstructive) ∧
      copyModel.inputsᶜ ⊆ copyModel.outputs :=
  ⟨fun _ ↦ rfl, listCells.toListDownward_tauMonoidal _,
    notAlignment_isConstructive.nonInputs_sub_outputs⟩

/-- The alignment that the converse derives from `downward`. -/
noncomputable abbrev derived : VariableAlignment copyModel copyModel :=
  alignmentOfDownward downward (listCells.toListDownward_typeMap _) enumeration

/-- **The conclusions of the converse of Theorem 25 are not vacuous.** The cells of the two
variables are disjoint. The derived alignment is constructive, each variable is its own cell,
and `τ` negates: it reads `false` as `true`. -/
theorem converse_conclusions :
    (listCells.cells false).Disjoint (listCells.cells true) ∧ derived.IsConstructive ∧
      (∀ y, derived.cell y = some y) ∧ derived.tau true (fun _ ↦ false) = true :=
  ⟨cells_disjoint downward (listCells.toListDownward_typeMap _) enumeration _ _ (by decide),
    alignmentOfDownward_isConstructive _ _ _ (listCells.toListDownward_tauMonoidal _)
      notAlignment_isConstructive.nonInputs_sub_outputs,
    listCells.alignmentOfDownward_cell_eq _ _, rfl⟩

/-- The cell alignment that Remark 20 derives from the negation alignment, read as a downward
abstraction `(V*, V*) ⇄ (V*, V*)`. -/
noncomputable abbrev remark20Derived : CellAlignment Val Val :=
  remark20_cellAlignment listCells.toVarDownward listCells.toVarDownward_typeMap
    (all := [false, true]) (by decide) (by decide)

/-- **Remark 20 is not vacuous.** The type map of `listCells.toVarDownward` is monoidal, and the
alignment that Remark 20 derives from it gives each variable its own cell and negates. -/
theorem remark20_example :
    (∀ y, remark20Derived.cell y = some y) ∧ remark20Derived.tau true (fun _ ↦ false) = true :=
  ⟨fun y ↦ (remark20_cellAlignment_cell _ _ _ _).2 (List.mem_singleton_self y), rfl⟩

end Example

end CompositionalAbstraction.Causal
