import LeanInterp.CompositionalAbstraction.Causal.Bridge

/-!
# The converse of Theorem 25 from an arbitrary downward abstraction (Lorenz and Tull, App. A)

A causal model has variables. A high-level model `H` describes a system coarsely, and a
low-level model `L` describes it in detail. A **disjoint variable alignment** (Definition 19)
gives each high-level variable `X` its own **cell** `π(X)` of low-level variables, and a map
`τ_X` that reads the values of the cell as a value of `X`. No low-level variable lies in two
cells. A **downward abstraction** (Definition 15) between two models of queries sends each
high-level type `T` to a low-level type `π(T)` and each high-level query to a low-level query.
It reads low-level values as high-level ones with surjective maps `τ_T`, and the two answers to
corresponding queries agree through `τ`. Theorem 25 says that an alignment is a constructive
abstraction exactly when it is a downward abstraction between the models of abstract
Do-queries. Here `π` on types is `D.typeMap`.

`Causal/Constructive.lean` proves both directions for a given disjoint variable alignment. The
paper's converse says more. It starts from any downward abstraction whose map on types is
monoidal, and it derives that the cells are disjoint. This file proves that converse.

The argument needs types that are **lists** of variables, as in the paper. A list can repeat a
variable and a set cannot. Take the high-level query that fixes every non-input. Its inputs list
every high-level variable once. The downward abstraction sends it to a low-level query, and a
low-level query never repeats an input. Its inputs are the cells `π(X)` laid end to end. So no
low-level variable lies in two cells, and no cell repeats a variable.

## Main declarations

* `OpenModel.doListSignature`, `OpenModel.doListModel`: the abstract Do-queries with list types.
* `OpenModel.Enumeration`: lists of the high-level inputs, non-inputs and outputs.
* `cells_nodup`, `cells_disjoint`, `cells_inputs`, `cells_outputs`, `cells_nonInputs`: the cells
  of a downward abstraction with monoidal type map are disjoint, have no repeats, and respect
  inputs and outputs. This is the paper's new step.
* `alignmentOfDownward`: the disjoint variable alignment that the abstraction defines.
* `alignmentOfDownward_isConstructive`, `theorem25_converse`: with a monoidal `τ`, this
  alignment is a constructive abstraction (Definition 24).
* `VariableAlignment.ListCells.toListDownward`: the forward direction on lists.

`Causal/VariableSignature.lean` gives a small example where every hypothesis holds.

## Hypotheses beyond the paper

* The type map is `T ↦ T.flatMap c` (`hmon`). This is the paper's "π is a monoidal functor".
* `τ` reads each variable of a list off its own block (`TauMonoidal`). This is the paper's
  "extend τ by taking products as in (14)".
* The high-level model has finitely many variables, listed without repeats (`Enumeration`).
* Every high-level non-input is an output (`hout`). This is part of Definition 24 in our encoding
  (`VariableAlignment.IsConstructive`), so the conclusion needs it.

We write `V^in` for the inputs and `V^{in⊥}` for the non-inputs, as the paper does.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction

universe u v

/-! ## Do-queries with list types -/

namespace OpenModel

variable {V : Type u} {Val : V → Type v} (M : OpenModel Val)

/-- The **abstract Do-queries with list types** (Section 3.2.3). Types are lists of variables, as
in the paper. There is a query `Do(Z) : X ⊗ Z → Y` exactly when `X ++ Z` has no repeats, `X`
lists the inputs, `Z` lists non-inputs, and `Y` lists outputs without repeats. Such a query is
unique, so its type is a proposition. -/
abbrev doListSignature : ParamQuerySignature where
  Ty := List V
  Query X Z Y := PLift ((X ++ Z).Nodup ∧ {v | v ∈ X} = M.inputs ∧ {v | v ∈ Z} ⊆ M.inputsᶜ ∧
    Y.Nodup ∧ {v | v ∈ Y} ⊆ M.outputs)

variable [∀ X, Nonempty (Val X)]

/-- The open channel does not change when its fixed sets are replaced by equal sets, and its
outputs are read off a larger set of outputs. -/
theorem doChannel_restrict_of_eq {A A' B B' O O' : Set V} (hA : A = A') (hB : B = B')
    (hO : O ⊆ O') (a : Setting Val A') (b : Setting Val B') :
    M.doChannel A B O (a.restrict hA.subset, b.restrict hB.subset) =
      (M.doChannel A' B' O' (a, b)).restrict hO := by
  subst hA hB
  rfl

/-- **Lists of the variables of a model**: its inputs, its non-inputs and its outputs. The inputs
and non-inputs together have no repeats, nor do the outputs. Such lists exist when the model has
finitely many variables, as in the paper. -/
structure Enumeration where
  /-- The input variables. -/
  inList : List V
  /-- The non-input variables. -/
  nonList : List V
  /-- The output variables. -/
  outList : List V
  /-- `inList` lists exactly the inputs. -/
  mem_inList : ∀ X, X ∈ inList ↔ X ∈ M.inputs
  /-- `nonList` lists exactly the non-inputs. -/
  mem_nonList : ∀ X, X ∈ nonList ↔ X ∉ M.inputs
  /-- `outList` lists exactly the outputs. -/
  mem_outList : ∀ X, X ∈ outList ↔ X ∈ M.outputs
  /-- No variable appears twice among the inputs and non-inputs. -/
  nodup_inputs : (inList ++ nonList).Nodup
  /-- No output appears twice. -/
  nodup_outputs : outList.Nodup

variable {M}

/-- The query that fixes every non-input and reads every output:
`Do(V^{in⊥}) : V^in ⊗ V^{in⊥} → V^out`. Its inputs list every variable exactly once. -/
def Enumeration.fullQuery (E : M.Enumeration) :
    M.doListSignature.Query E.inList E.nonList E.outList :=
  ⟨E.nodup_inputs, Set.ext E.mem_inList, fun X hX ↦ (E.mem_nonList X).1 hX, E.nodup_outputs,
    fun X hX ↦ (E.mem_outList X).1 hX⟩

omit [∀ X, Nonempty (Val X)] in
/-- Every variable is an input or a non-input, so it appears in `inList ++ nonList`. -/
theorem Enumeration.mem_all (E : M.Enumeration) (X : V) : X ∈ E.inList ++ E.nonList := by
  by_cases h : X ∈ M.inputs
  · exact List.mem_append_left _ ((E.mem_inList X).2 h)
  · exact List.mem_append_right _ ((E.mem_nonList X).2 h)

end OpenModel

section DoListModel

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)] (M : OpenModel Val)

/-- **The model of abstract Do-queries with list types** in the category of functions. A list `T`
is answered by the settings of its members, and `Do(Z)` by the open channel on the underlying sets
(Equation (10)). A list with repeats gets the same object as the list without them. No query uses
such a list as an input, since query inputs have no repeats. -/
noncomputable def OpenModel.doListModel : ParamQueryModel M.doListSignature (Type u) where
  obj T := Setting Val {v | v ∈ T}
  sem {X Z Y} _ := TypeCat.ofHom (M.doChannel {v | v ∈ X} {v | v ∈ Z} {v | v ∈ Y})

end DoListModel

/-! ## Cells given by lists -/

section Cells

universe u' v'

variable {VL : Type u} {VH : Type u'} (c : VH → List VL)

open Classical in
/-- The **owner** of a low-level variable `y`: a high-level variable whose cell `c X` contains
`y`, or `none` if no cell does. When the cells are disjoint the owner is unique. -/
noncomputable def listOwner (y : VL) : Option VH :=
  if h : ∃ X, y ∈ c X then some h.choose else none

variable {c}

/-- With disjoint cells, `X` owns `y` exactly when `y` lies in the cell of `X`. -/
theorem listOwner_eq_some_iff (hdisj : ∀ X Y, X ≠ Y → (c X).Disjoint (c Y)) {y : VL} {X : VH} :
    listOwner c y = some X ↔ y ∈ c X := by
  unfold listOwner
  split_ifs with h
  · refine ⟨fun hX ↦ Option.some_injective _ hX ▸ h.choose_spec, fun hy ↦ ?_⟩
    by_contra hne
    have hXY : h.choose ≠ X := fun e ↦ hne (congrArg some e)
    exact List.disjoint_left.1 (hdisj _ _ hXY) h.choose_spec hy
  · exact iff_of_false id fun hy ↦ h ⟨X, hy⟩

/-- Restricting a setting to an equal set of variables is surjective. -/
theorem Setting.restrict_surjective_of_eq {Val : VL → Type v} {S T : Set VL} (h : S = T) :
    Function.Surjective (Setting.restrict (Val := Val) h.subset) :=
  fun s ↦ ⟨s.restrict h.symm.subset, rfl⟩

/-- A surjective map onto the settings of the one-element list `[X]` stays surjective when we
read off the value of `X`. -/
theorem surjective_read_singleton {S : Type*} {Val : VH → Type v} {X : VH}
    {f : S → Setting Val {v | v ∈ [X]}} (hf : Function.Surjective f) :
    Function.Surjective fun s ↦ f s ⟨X, List.mem_singleton_self X⟩ := by
  intro x
  obtain ⟨s, hs⟩ := hf fun v ↦
    cast (congrArg Val (List.mem_singleton.1 (v.property : v.val ∈ [X]))).symm x
  exact ⟨s, (congrFun hs _).trans rfl⟩

/-- **A cell alignment from list cells** (Definition 19). The cells `c X` are disjoint, and each
`t X : ⟦c X⟧ → ⟦X⟧` is surjective. The owner of `y` is the `X` with `y ∈ c X`. -/
noncomputable def CellAlignment.ofLists {ValL : VL → Type v} {ValH : VH → Type v'}
    (hdisj : ∀ X Y, X ≠ Y → (c X).Disjoint (c Y))
    (t : ∀ X, Setting ValL {y | y ∈ c X} → ValH X) (ht : ∀ X, Function.Surjective (t X)) :
    CellAlignment ValL ValH where
  cell := listOwner c
  tau X w := t X (w.restrict fun _ hy ↦ (listOwner_eq_some_iff hdisj).2 hy)
  tau_surjective X x := by
    obtain ⟨w, hw⟩ := ht X x
    exact ⟨fun y ↦ w ⟨y, (listOwner_eq_some_iff hdisj).1 y.property⟩, hw⟩

end Cells

/-! ## The cells of a monoidal downward abstraction are disjoint -/

section Converse

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] {L : OpenModel ValL} {H : OpenModel ValH}
  (D : ParamDownwardAbstraction L.doListModel H.doListModel) {c : VH → List VL}
  (hmon : ∀ T, D.typeMap T = T.flatMap c) (E : H.Enumeration)

include hmon in
/-- A low-level variable lies in `π(T)` exactly when it lies in the cell of some member of `T`. -/
theorem mem_typeMap {T : List VH} {y : VL} : y ∈ D.typeMap T ↔ ∃ X ∈ T, y ∈ c X := by
  rw [hmon, List.mem_flatMap]

include hmon in
/-- The image `π([X])` of a one-element list is the cell `c X`. -/
theorem typeMap_singleton (X : VH) : {y | y ∈ D.typeMap [X]} = {y | y ∈ c X} := by
  rw [hmon, List.flatMap_singleton]

include hmon in
/-- Membership form of `typeMap_singleton`. -/
theorem mem_typeMap_singleton_iff {X : VH} {y : VL} : y ∈ D.typeMap [X] ↔ y ∈ c X := by
  rw [hmon, List.flatMap_singleton]

include hmon E in
/-- **The low-level image of the full query** (App. A, proof of Theorem 25). The full high-level
query `Do(V^{in⊥}) : V^in ⊗ V^{in⊥} → V^out` of `H` goes to a low-level query. So the cells of
all high-level variables, laid end to end, have no repeats. The cells of the inputs are the
low-level inputs. The cells of the non-inputs are non-inputs. The cells of outputs are outputs. -/
theorem lowFullQuery :
    ((E.inList ++ E.nonList).flatMap c).Nodup ∧ {y | y ∈ E.inList.flatMap c} = L.inputs ∧
      {y | y ∈ E.nonList.flatMap c} ⊆ L.inputsᶜ ∧ {y | y ∈ E.outList.flatMap c} ⊆ L.outputs := by
  obtain ⟨h1, h2, h3, -, h5⟩ := (D.queryMap E.fullQuery).down
  simp only [hmon] at h1 h2 h3 h5
  exact ⟨List.flatMap_append ▸ h1, h2, h3, h5⟩

include hmon E in
/-- **No cell repeats a variable** (App. A). -/
theorem cells_nodup (X : VH) : (c X).Nodup :=
  (List.nodup_flatMap.1 (lowFullQuery D hmon E).1).1 X (E.mem_all X)

include hmon E in
/-- **The cells are disjoint** (App. A): the paper's new step in the converse of Theorem 25. -/
theorem cells_disjoint (X Y : VH) (hXY : X ≠ Y) : (c X).Disjoint (c Y) := by
  have hp := (List.nodup_flatMap.1 (lowFullQuery D hmon E).1).2
  -- `Pairwise.forall` needs to know that disjointness of cells is symmetric.
  have : Std.Symm (Function.onFun List.Disjoint c) := ⟨fun _ _ h ↦ List.Disjoint.symm h⟩
  exact hp.forall (E.mem_all X) (E.mem_all Y) hXY

include hmon E in
/-- The cells of the high-level inputs are exactly the low-level inputs: `π(V_H^in) = V_L^in`. -/
theorem cells_inputs : {y | ∃ X ∈ H.inputs, y ∈ c X} = L.inputs := by
  rw [← (lowFullQuery D hmon E).2.1]
  ext y
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, E.mem_inList]

include hmon E in
/-- The cells of high-level outputs consist of low-level outputs: `π(V_H^out) ⊆ V_L^out`. -/
theorem cells_outputs {X : VH} {y : VL} (hX : X ∈ H.outputs) (hy : y ∈ c X) : y ∈ L.outputs :=
  (lowFullQuery D hmon E).2.2.2 (List.mem_flatMap.2 ⟨X, (E.mem_outList X).2 hX, hy⟩)

include hmon E in
/-- The cells of high-level non-inputs consist of low-level non-inputs. -/
theorem cells_nonInputs {X : VH} {y : VL} (hX : X ∉ H.inputs) (hy : y ∈ c X) : y ∉ L.inputs :=
  (lowFullQuery D hmon E).2.2.1 (List.mem_flatMap.2 ⟨X, (E.mem_nonList X).2 hX, hy⟩)

/-! ## The derived disjoint variable alignment -/

/-- The map `τ_X : ⟦c X⟧ → ⟦X⟧` read off `τ_{[X]}`: view a setting of the cell as a setting of
`π([X])`, apply `τ_{[X]}`, and read the value of `X`. -/
noncomputable def singleTau (X : VH) (w : Setting ValL {y | y ∈ c X}) : ValH X :=
  D.tau [X] (w.restrict (typeMap_singleton D hmon X).subset) ⟨X, List.mem_singleton_self X⟩

/-- Each `τ_X` is surjective, because `τ_{[X]}` is epic. -/
theorem singleTau_surjective (X : VH) : Function.Surjective (singleTau D hmon X) :=
  (surjective_read_singleton ((types_epi_iff _).1 (D.tau_epi [X]))).comp
    (Setting.restrict_surjective_of_eq (typeMap_singleton D hmon X))

include hmon E in
/-- **The disjoint variable alignment of a monoidal downward abstraction** (App. A). The cell of
`X` is `c X`, and `τ_X` is read off `τ_{[X]}`. The conditions of Definition 19 hold by
`cells_disjoint`, `cells_inputs` and `cells_outputs`. -/
noncomputable def alignmentOfDownward : VariableAlignment L H where
  toCellAlignment :=
    CellAlignment.ofLists (cells_disjoint D hmon E) (singleTau D hmon) (singleTau_surjective D hmon)
  inputs_eq y := by
    rw [← cells_inputs D hmon E]
    simp only [Set.mem_ofPred_eq, CellAlignment.ofLists, listOwner_eq_some_iff
      (cells_disjoint D hmon E)]
  outputs_sub _ _ hy hX :=
    cells_outputs D hmon E hX ((listOwner_eq_some_iff (cells_disjoint D hmon E)).1 hy)

/-- `X` owns `y` in the derived alignment exactly when `y` lies in the cell `c X`. -/
theorem alignmentOfDownward_cell {y : VL} {X : VH} :
    (alignmentOfDownward D hmon E).cell y = some X ↔ y ∈ c X :=
  listOwner_eq_some_iff (cells_disjoint D hmon E)

/-! ## Constructiveness of the derived alignment -/

/-- Consistency (15) for a list query, applied to a pair of low-level settings: abstracting the
low-level answer gives the high-level answer to the abstracted inputs. -/
theorem consistent_apply {X Z Y : List VH}
    (q : H.doListSignature.Query X Z Y) (a : Setting ValL {y | y ∈ D.typeMap X})
    (b : Setting ValL {y | y ∈ D.typeMap Z}) :
    D.tau Y (L.doChannel {y | y ∈ D.typeMap X} {y | y ∈ D.typeMap Z} {y | y ∈ D.typeMap Y}
      (a, b)) = H.doChannel {v | v ∈ X} {v | v ∈ Z} {v | v ∈ Y} (D.tau X a, D.tau Z b) := by
  exact ConcreteCategory.congr_hom (D.consistent q)
    (show Setting ValL {y | y ∈ D.typeMap X} × Setting ValL {y | y ∈ D.typeMap Z} from (a, b))

include hmon in
/-- The cell of a member `X` of `T` lies inside `π(T)`. -/
theorem typeMap_singleton_subset {T : List VH} {X : VH} (hX : X ∈ T) :
    {y | y ∈ D.typeMap [X]} ⊆ {y | y ∈ D.typeMap T} := fun _ hy ↦
  (mem_typeMap D hmon).2 ⟨X, hX, (mem_typeMap_singleton_iff D hmon).1 hy⟩

/-- **`τ` is monoidal** (hypothesis beyond the paper's statement). For every list `T`, the map
`τ_T` reads each member `X` off its own block `π([X])`, with `τ_{[X]}`. The paper builds `τ` on
lists this way, "by taking products as in (14)". -/
def TauMonoidal : Prop :=
  ∀ (T : List VH) (w : Setting ValL {y | y ∈ D.typeMap T}) (X : VH) (hX : X ∈ T),
    D.tau T w ⟨X, hX⟩ =
      D.tau [X] (w.restrict (typeMap_singleton_subset D hmon hX)) ⟨X, List.mem_singleton_self X⟩

/-- The low-level variables of `π(T)` are the cells of the members of `T`. -/
theorem typeMap_eq_cellSet {T : List VH} {P : Set VH} (hT : {X | X ∈ T} = P) :
    {y | y ∈ D.typeMap T} = (alignmentOfDownward D hmon E).cellSet P := by
  subst hT
  ext y
  simp only [Set.mem_ofPred_eq, mem_typeMap D hmon, CellAlignment.cellSet,
    alignmentOfDownward_cell]

/-- With a monoidal `τ`, the map `τ_T` on lists is the map `τ_P` on the set `P` of members of `T`
(Equation (14)), up to the equality of the underlying sets. -/
theorem tau_restrict_cellSet (htau : TauMonoidal D hmon) {T : List VH} {P : Set VH}
    (hT : {X | X ∈ T} = P) (w : Setting ValL ((alignmentOfDownward D hmon E).cellSet P)) :
    D.tau T (w.restrict (typeMap_eq_cellSet D hmon E hT).subset) =
      ((alignmentOfDownward D hmon E).tauSet P w).restrict hT.subset := by
  funext ⟨X, hX⟩
  exact (htau T _ X hX).trans rfl

/-- **Theorem 25, converse** (App. A). Take a downward abstraction between the Do-query models
on lists, whose map on types is monoidal (`hmon`) and whose `τ` is monoidal (`htau`), and
assume that every high-level non-input is an output. Then the derived disjoint variable alignment
is a constructive abstraction (Definition 24). For each set `S` of non-inputs, Equation (21) is
naturality at the query `Do(S) : V_H^in ⊗ S → V_H^out`, with `S` listed in the order of `E`. -/
theorem alignmentOfDownward_isConstructive (htau : TauMonoidal D hmon)
    (hout : H.inputsᶜ ⊆ H.outputs) : (alignmentOfDownward D hmon E).IsConstructive := by
  classical
  refine ⟨hout, fun S hS i s ↦ ?_⟩
  let Z := E.nonList.filter (· ∈ S)
  have hZ : {X | X ∈ Z} = S := by
    ext X
    simp only [Z, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, E.mem_nonList]
    exact ⟨And.right, fun h ↦ ⟨hS h, h⟩⟩
  have hin : {X | X ∈ E.inList} = H.inputs := Set.ext E.mem_inList
  have hOutList : {X | X ∈ E.outList} = H.outputs := Set.ext E.mem_outList
  -- The query `Do(S) : V^in ⊗ S → V^out`, with `S` listed in the order of `E`.
  have q : H.doListSignature.Query E.inList Z E.outList :=
    ⟨E.nodup_inputs.sublist (List.filter_sublist.append_left _), hin, hZ ▸ hS, E.nodup_outputs,
      hOutList.subset⟩
  -- The low-level types of the query are the cell sets of its high-level types.
  have eIn := typeMap_eq_cellSet D hmon E hin
  have eZ := typeMap_eq_cellSet D hmon E hZ
  have eOut := typeMap_eq_cellSet D hmon E hOutList
  -- Naturality at `Do(S)`, rewritten from lists to the sets of Equation (21).
  have key := consistent_apply D q (i.restrict eIn.subset) (s.restrict eZ.subset)
  rw [L.doChannel_restrict_of_eq eIn eZ eOut.subset, tau_restrict_cellSet D hmon E htau hOutList,
    tau_restrict_cellSet D hmon E htau hin, tau_restrict_cellSet D hmon E htau hZ,
    H.doChannel_restrict_of_eq hin hZ hOutList.subset] at key
  funext ⟨X, hX⟩
  exact congrFun key ⟨X, (E.mem_outList X).2 hX⟩

include E in
/-- **Theorem 25, converse, packaged** (App. A). A downward abstraction between the Do-query
models on lists, monoidal on types and on `τ`, over a high-level model with finitely many
variables whose non-inputs are outputs, comes from a constructive abstraction: there is a disjoint
variable alignment with cells `c X` that is constructive (Definition 24). -/
theorem theorem25_converse (htau : TauMonoidal D hmon) (hout : H.inputsᶜ ⊆ H.outputs) :
    ∃ A : VariableAlignment L H, (∀ y X, A.cell y = some X ↔ y ∈ c X) ∧ A.IsConstructive :=
  ⟨alignmentOfDownward D hmon E, fun _ _ ↦ alignmentOfDownward_cell D hmon E,
    alignmentOfDownward_isConstructive D hmon E htau hout⟩

end Converse

/-! ## Theorem 25 on lists, forward direction -/

section Forward

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  {L : OpenModel ValL} {H : OpenModel ValH}

/-- **List cells** for a disjoint variable alignment: each cell `π(X)` listed without repeats. -/
structure VariableAlignment.ListCells (A : VariableAlignment L H) where
  /-- The cell of `X`, as a list. -/
  cells : VH → List VL
  /-- `cells X` lists exactly the cell of `X`. -/
  mem_cells : ∀ y X, y ∈ cells X ↔ A.cell y = some X
  /-- No cell lists a variable twice. -/
  nodup_cells : ∀ X, (cells X).Nodup

namespace VariableAlignment.ListCells

variable {A : VariableAlignment L H} (C : A.ListCells)

/-- The members of `T.flatMap cells` are the cells of the members of `T` (Equation (14)). -/
theorem flatMap_eq_cellSet {T : List VH} {P : Set VH} (hT : {X | X ∈ T} = P) :
    {y | y ∈ T.flatMap C.cells} = A.cellSet P := by
  subst hT
  ext y
  simp only [Set.mem_ofPred_eq, List.mem_flatMap, C.mem_cells, CellAlignment.cellSet]

/-- A list of high-level variables without repeats has cells without repeats. -/
theorem nodup_flatMap {T : List VH} (hT : T.Nodup) : (T.flatMap C.cells).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun X _ ↦ C.nodup_cells X, hT.imp fun {X Y} hXY ↦ ?_⟩
  refine List.disjoint_left.2 fun y hX hY ↦ hXY (Option.some_injective _ ?_)
  exact ((C.mem_cells y X).1 hX).symm.trans ((C.mem_cells y Y).1 hY)

/-- `τ_T` on a list `T`: the map `τ_P` of Equation (14) on the set `P` of members of `T`. -/
def tauList (T : List VH) (w : Setting ValL {y | y ∈ T.flatMap C.cells}) :
    Setting ValH {X | X ∈ T} :=
  A.tauSet {X | X ∈ T} (w.restrict (C.flatMap_eq_cellSet rfl).symm.subset)

/-- Each `τ_T` is surjective. -/
theorem tauList_surjective (T : List VH) : Function.Surjective (C.tauList T) :=
  (A.tauSet_surjective _).comp (Setting.restrict_surjective_of_eq (C.flatMap_eq_cellSet rfl).symm)

/-- The query map on lists: `Do(Z) : X ⊗ Z → Y` goes to `Do(π Z) : π X ⊗ π Z → π Y`. -/
def queryMap {X Z Y : List VH} (q : H.doListSignature.Query X Z Y) :
    L.doListSignature.Query (X.flatMap C.cells) (Z.flatMap C.cells) (Y.flatMap C.cells) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := q.down
  refine ⟨List.flatMap_append ▸ C.nodup_flatMap h1, ?_, ?_, C.nodup_flatMap h4, ?_⟩
  · rw [C.flatMap_eq_cellSet h2, A.cellSet_inputs]
  · exact (C.flatMap_eq_cellSet rfl).subset.trans (A.cellSet_nonInputs h3)
  · exact (C.flatMap_eq_cellSet rfl).subset.trans
      ((A.cellSet_mono h5).trans A.cellSet_outputs_subset)

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- Equation (21) on lists: a constructive abstraction is consistent at every list query. -/
theorem tauList_doChannel (h : A.IsConstructive) {X Z Y : List VH} (hX : {v | v ∈ X} = H.inputs)
    (hZ : {v | v ∈ Z} ⊆ H.inputsᶜ) (hY : {v | v ∈ Y} ⊆ H.outputs)
    (a : Setting ValL {y | y ∈ X.flatMap C.cells}) (b : Setting ValL {y | y ∈ Z.flatMap C.cells}) :
    C.tauList Y (L.doChannel {y | y ∈ X.flatMap C.cells} {y | y ∈ Z.flatMap C.cells}
      {y | y ∈ Y.flatMap C.cells} (a, b)) =
      H.doChannel {v | v ∈ X} {v | v ∈ Z} {v | v ∈ Y} (C.tauList X a, C.tauList Z b) := by
  have eX := C.flatMap_eq_cellSet hX
  have eZ := C.flatMap_eq_cellSet (T := Z) rfl
  funext ⟨V, hV⟩
  have key := h.commutes_at hZ (a.restrict eX.symm.subset) (b.restrict eZ.symm.subset) (hY hV)
  rw [OpenModel.fix_restrict_of_eq eX.symm, OpenModel.fix_restrict_of_eq eZ.symm] at key
  have hXa : C.tauList X a =
      (A.tauSet H.inputs (a.restrict eX.symm.subset)).restrict hX.subset := rfl
  change _ = H.run (OpenModel.fix _ (C.tauList X a) * OpenModel.fix _ (C.tauList Z b)) V
  rw [hXa, OpenModel.fix_restrict_of_eq hX]
  exact key

/-- **Theorem 25 on lists, forward direction.** A constructive abstraction with list cells gives
a downward abstraction between the Do-query models on lists. Its type map is `T ↦ T.flatMap c`
and its `τ` is monoidal, so it meets every hypothesis of the converse. -/
noncomputable def toListDownward (h : A.IsConstructive) :
    ParamDownwardAbstraction L.doListModel H.doListModel where
  typeMap T := T.flatMap C.cells
  tau T := TypeCat.ofHom (C.tauList T)
  tau_epi T := (types_epi_iff _).2 (C.tauList_surjective T)
  tau_deterministic _ := inferInstance
  queryMap q := C.queryMap q
  consistent q := by
    obtain ⟨-, hX, hZ, -, hY⟩ := q.down
    ext ⟨a, b⟩
    exact C.tauList_doChannel h hX hZ hY a b

/-- The type map of `toListDownward` is monoidal. -/
theorem toListDownward_typeMap (h : A.IsConstructive) (T : List VH) :
    (C.toListDownward h).typeMap T = T.flatMap C.cells := rfl

/-- The abstraction map of `toListDownward` is monoidal. -/
theorem toListDownward_tauMonoidal (h : A.IsConstructive) :
    TauMonoidal (C.toListDownward h) (C.toListDownward_typeMap h) :=
  fun _ _ _ _ ↦ rfl

/-- **Round trip.** The converse, applied to `toListDownward`, gives back the cells of `A`. -/
theorem alignmentOfDownward_cell_eq (h : A.IsConstructive) (E : H.Enumeration) (y : VL) :
    (alignmentOfDownward (C.toListDownward h) (C.toListDownward_typeMap h) E).cell y =
      A.cell y :=
  Option.ext fun X ↦ (alignmentOfDownward_cell _ _ E).trans (C.mem_cells y X)

end VariableAlignment.ListCells

end Forward

end CompositionalAbstraction.Causal
