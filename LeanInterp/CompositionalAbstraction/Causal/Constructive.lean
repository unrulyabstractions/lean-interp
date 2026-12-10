import LeanInterp.CompositionalAbstraction.Causal.ExactTransformation

/-!
# Constructive abstraction (Lorenz and Tull, Section 5.2)

A **disjoint variable alignment** (Definition 19) assigns to each high-level variable `X` a set
`π(X)` of low-level variables, the sets being disjoint, and a surjective map
`τ_X : ⟦π(X)⟧ → ⟦X⟧` that reads the values of those low-level variables as a value of `X`. The
high-level inputs must correspond exactly to the low-level inputs, and high-level outputs to
low-level outputs.

**Constructive abstraction** (Definition 24) asks that, for every set `S` of high-level non-inputs,
opening the low-level model at `π(S)` and abstracting gives the same as abstracting and opening
the high-level model at `S` (Equation (21)):

  `τ ∘ L⃗_{Do(π S)} = H⃗_{Do(S)} ∘ (τ × τ)`.

Here "opening at `S`" means the variables of `S` become extra inputs: the abstract Do-query of
Section 3.2.3. Theorem 25 says that this is exactly a downward abstraction between the models of
abstract Do-queries. Corollary 26 turns it, through Proposition 18, into an upward abstraction
between concrete Do-interventions: `Do(π(S) = s)` goes up to `Do(S = τ(s))`.

## How we encode the alignment

We give the partition the way Geiger et al. do: each low-level variable `y` has an owner
`cell y : Option VH`, with `none` for variables that no high-level variable uses. Then
`π(X) = {y | cell y = some X}`, and the sets `π(X)` are disjoint by construction.

## Main declarations

* `CellAlignment`, `VariableAlignment`: Definition 19 (in `Type`). A `CellAlignment` is the data
  of cells and maps `τ_X`; a `VariableAlignment` adds the conditions on inputs and outputs.
* `CellAlignment.cellSet`, `CellAlignment.tauSet`: `π` and `τ` extended to sets of variables,
  Equation (14).
* `VariableAlignment.IsConstructive`: Definition 24.
* `VariableAlignment.toDownward`, `isConstructive_iff_downward`: Theorem 25.
* `VariableAlignment.toConcreteUpward`: Corollary 26.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction

universe u v u' v'

section Alignment

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}

/-- **The data of a disjoint variable alignment** (Definition 19), without reference to inputs and
outputs. Each low-level variable has at most one high-level owner, so the cells
`π(X) = {y | cell y = some X}` are disjoint, and each `τ_X : ⟦π(X)⟧ → ⟦X⟧` is surjective (the
deterministic epimorphisms of `Type`). -/
structure CellAlignment (ValL : VL → Type v) (ValH : VH → Type v') where
  /-- The owner of each low-level variable: `π(X) = {y | cell y = some X}`. -/
  cell : VL → Option VH
  /-- The abstraction map `τ_X : ⟦π(X)⟧ → ⟦X⟧`. -/
  tau : ∀ X, Setting ValL {y | cell y = some X} → ValH X
  /-- Each `τ_X` is surjective. -/
  tau_surjective : ∀ X, Function.Surjective (tau X)

namespace CellAlignment

variable (A : CellAlignment ValL ValH)

/-- The cell `π(X)` of a high-level variable. -/
def cellOf (X : VH) : Set VL := {y | A.cell y = some X}

/-- `π(S)`: the union of the cells of the variables in `S` (Equation (14)). -/
def cellSet (S : Set VH) : Set VL := {y | ∃ X ∈ S, A.cell y = some X}

/-- `τ_S : ⟦π(S)⟧ → ⟦S⟧`: read each high-level variable off its own cell (Equation (14)). -/
def tauSet (S : Set VH) (w : Setting ValL (A.cellSet S)) : Setting ValH S :=
  fun X ↦ A.tau X fun y ↦ w ⟨y, ⟨X, X.property, y.property⟩⟩

/-- `π` is monotone on sets of variables. -/
theorem cellSet_mono {S T : Set VH} (h : S ⊆ T) : A.cellSet S ⊆ A.cellSet T := by
  rintro y ⟨X, hX, hy⟩
  exact ⟨X, h hX, hy⟩

/-- `τ_S` is surjective: pick a preimage in each cell. -/
theorem tauSet_surjective (S : Set VH) : Function.Surjective (A.tauSet S) := by
  intro t
  choose pre hpre using fun X : S ↦ A.tau_surjective X (t X)
  have owner : ∀ y : A.cellSet S, ∃ X : S, A.cell y = some X := fun y ↦
    let ⟨X, hX, hy⟩ := y.property; ⟨⟨X, hX⟩, hy⟩
  choose own hown using owner
  refine ⟨fun y ↦ pre (own y) ⟨y, hown y⟩, ?_⟩
  funext X
  simp only [tauSet]
  have hfun : (fun y : {y | A.cell y = some X.val} ↦
      pre (own ⟨y, ⟨X, X.property, y.property⟩⟩) ⟨y, hown ⟨y, ⟨X, X.property, y.property⟩⟩⟩) =
      pre X := by
    funext y
    have key : ∀ (Z : S) (h : A.cell y = some Z), Z = X → pre Z ⟨y, h⟩ = pre X y := by
      rintro Z h rfl; rfl
    apply key
    apply Subtype.ext
    have h1 := hown ⟨y, ⟨X, X.property, y.property⟩⟩
    have h2 : A.cell y = some X.val := y.property
    rw [h1] at h2
    exact Option.some_injective _ h2
  rw [hfun]
  exact hpre X

end CellAlignment

/-- **Definition 19 (disjoint variable alignment)** between open models `L` and `H` in the
category of functions: cells and surjective maps `τ_X` (a `CellAlignment`) such that the cells of
the high-level inputs are exactly the low-level inputs and the cells of high-level outputs consist
of low-level outputs. -/
structure VariableAlignment (L : OpenModel ValL) (H : OpenModel ValH) extends
    CellAlignment ValL ValH where
  /-- `π(V_H^in) = V_L^in`. -/
  inputs_eq : ∀ y, y ∈ L.inputs ↔ ∃ X ∈ H.inputs, cell y = some X
  /-- `π(V_H^out) ⊆ V_L^out`. -/
  outputs_sub : ∀ y X, cell y = some X → X ∈ H.outputs → y ∈ L.outputs

namespace VariableAlignment

variable {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

/-- The cells of the high-level inputs are the low-level inputs. -/
theorem cellSet_inputs : A.cellSet H.inputs = L.inputs :=
  Set.ext fun y ↦ (A.inputs_eq y).symm

/-- The cells of the high-level outputs are low-level outputs. -/
theorem cellSet_outputs_subset : A.cellSet H.outputs ⊆ L.outputs := by
  rintro y ⟨X, hX, hy⟩
  exact A.outputs_sub y X hy hX

/-- The cells of high-level non-inputs are low-level non-inputs. -/
theorem cellSet_nonInputs {S : Set VH} (h : S ⊆ H.inputsᶜ) : A.cellSet S ⊆ L.inputsᶜ := by
  rintro y ⟨X, hX, hy⟩ hyin
  obtain ⟨X', hX', hy'⟩ := (A.inputs_eq y).1 hyin
  rw [hy] at hy'
  cases hy'
  exact h hX hX'

/-! ## Definition 24 -/

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- **Definition 24 (constructive abstraction).** Every high-level non-input is an output, and for
every set `S` of high-level non-inputs, Equation (21) holds: running the low-level model with
inputs `i` and the cells of `S` set to `s`, and reading off the high-level outputs with `τ`, gives
the same as running the high-level model with inputs `τ(i)` and `S` set to `τ(s)`. -/
structure IsConstructive : Prop where
  /-- `V_H^{in⊥} ⊆ V_H^out`, a standing assumption of Definition 24. -/
  nonInputs_sub_outputs : H.inputsᶜ ⊆ H.outputs
  /-- Equation (21), for every set `S` of high-level non-inputs. -/
  commutes : ∀ S ⊆ H.inputsᶜ, ∀ (i : Setting ValL (A.cellSet H.inputs))
    (s : Setting ValL (A.cellSet S)),
    A.tauSet H.outputs (L.doChannel (A.cellSet H.inputs) (A.cellSet S) (A.cellSet H.outputs)
      (i, s)) = H.doChannel H.inputs S H.outputs (A.tauSet H.inputs i, A.tauSet S s)

/-- Equation (21) read variable by variable: for each high-level output `X`, `τ_X` applied to the
low-level run equals the value of `X` in the high-level run. -/
theorem IsConstructive.commutes_at {A : VariableAlignment L H} (h : A.IsConstructive)
    {S : Set VH} (hS : S ⊆ H.inputsᶜ) (i : Setting ValL (A.cellSet H.inputs))
    (s : Setting ValL (A.cellSet S)) {X : VH} (hX : X ∈ H.outputs) :
    A.tau X (fun y ↦ L.run (OpenModel.fix (A.cellSet H.inputs) i *
        OpenModel.fix (A.cellSet S) s) y) =
      H.run (OpenModel.fix H.inputs (A.tauSet H.inputs i) * OpenModel.fix S (A.tauSet S s)) X :=
  congrFun (h.commutes S hS i s) ⟨X, hX⟩

end VariableAlignment

end Alignment

/-! ## Theorem 25 and Corollary 26 -/

section DoQueries

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

namespace VariableAlignment

/-- The type alignment that a disjoint variable alignment induces on the Do-query models:
`S ↦ π(S)` with `τ_S`. It is epic because each `τ_S` is surjective. -/
def typeAlignment : TypeAlignment L.doModel.obj H.doModel.obj where
  typeMap := A.cellSet
  tau S := TypeCat.ofHom (A.tauSet S)
  tau_epi S := (types_epi_iff _).2 (A.tauSet_surjective S)
  tau_deterministic _ := inferInstance

/-- The query map of Equation (58): the abstract Do-query `Do(S)` with outputs `O` goes to
`Do(π(S))` with outputs `π(O)`. -/
def doQueryMap {X Z Y : Set VH} (q : H.doSignature.Query X Z Y) :
    L.doSignature.Query (A.cellSet X) (A.cellSet Z) (A.cellSet Y) :=
  ⟨by rw [q.down.1, A.cellSet_inputs], A.cellSet_nonInputs q.down.2.1,
    (A.cellSet_mono q.down.2.2).trans A.cellSet_outputs_subset⟩

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- The query map of a downward abstraction between Do-query models is forced: there is at most
one Do-query of each type (proof of Theorem 25). -/
theorem queryMap_unique {X Z Y : Set VH}
    (f : H.doSignature.Query X Z Y →
      L.doSignature.Query (A.cellSet X) (A.cellSet Z) (A.cellSet Y))
    (q : H.doSignature.Query X Z Y) : f q = A.doQueryMap q := by
  cases f q; cases A.doQueryMap q; rfl

/-- Consistency (15) for the abstract Do-query `Do(Z)` with outputs `Y` holds exactly when, for
each high-level output in `Y`, the two runs agree. -/
theorem consistent_iff {Z Y : Set VH} (q : H.doSignature.Query H.inputs Z Y) :
    (L.doModel.sem (A.doQueryMap q) ≫ A.typeAlignment.tau Y =
      (A.typeAlignment.tau H.inputs ⊗ₘ A.typeAlignment.tau Z) ≫ H.doModel.sem q) ↔
    ∀ (i : Setting ValL (A.cellSet H.inputs)) (s : Setting ValL (A.cellSet Z)),
      A.tauSet Y (L.doChannel (A.cellSet H.inputs) (A.cellSet Z) (A.cellSet Y) (i, s)) =
        H.doChannel H.inputs Z Y (A.tauSet H.inputs i, A.tauSet Z s) := by
  constructor
  · intro h i s
    exact ConcreteCategory.congr_hom h
      (show Setting ValL (A.cellSet H.inputs) × Setting ValL (A.cellSet Z) from (i, s))
  · intro h
    ext ⟨i, s⟩
    exact h i s

/-- **Theorem 25, forward direction.** A constructive abstraction is a downward abstraction
between the models of abstract Do-queries, with `π(V_H^in) = V_L^in`. -/
noncomputable def toDownward (h : A.IsConstructive) :
    ParamDownwardAbstraction L.doModel H.doModel where
  toTypeAlignment := A.typeAlignment
  queryMap q := A.doQueryMap q
  consistent {X Z Y} q := by
    obtain ⟨hX, hZ, hY⟩ := q.down
    subst hX
    refine (A.consistent_iff q).2 fun i s ↦ ?_
    funext X
    exact h.commutes_at hZ i s (hY X.property)

/-- **Theorem 25, both directions.** For a disjoint variable alignment whose high-level non-inputs
are outputs, constructive abstraction holds exactly when the induced type alignment, with the
query map `Do(S) ↦ Do(π(S))`, is a downward abstraction between the Do-query models. (The query
map is forced, `queryMap_unique`.) -/
theorem isConstructive_iff_downward :
    A.IsConstructive ↔ H.inputsᶜ ⊆ H.outputs ∧ ∀ {X Z Y : Set VH} (q : H.doSignature.Query X Z Y),
      L.doModel.sem (A.doQueryMap q) ≫ A.typeAlignment.tau Y =
        (A.typeAlignment.tau X ⊗ₘ A.typeAlignment.tau Z) ≫ H.doModel.sem q := by
  constructor
  · intro h
    exact ⟨h.nonInputs_sub_outputs, fun q ↦ (A.toDownward h).consistent q⟩
  · rintro ⟨hout, hcons⟩
    refine ⟨hout, fun S hS i s ↦ ?_⟩
    have q : H.doSignature.Query H.inputs S H.outputs := ⟨rfl, hS, subset_rfl⟩
    exact (A.consistent_iff q).1 (hcons q) i s

/-- In `Type`, `τ` is surjective on sharp states: a sharp state is an element, and `τ_S` is
surjective. -/
theorem surjectiveOnSharp (h : A.IsConstructive) : (A.toDownward h).SurjectiveOnSharp := by
  intro Z sH
  obtain ⟨w, hw⟩ := A.tauSet_surjective Z (sH.state PUnit.unit)
  refine ⟨⟨TypeCat.ofHom fun _ ↦ w, inferInstance⟩, ?_⟩
  ext ⟨⟩
  exact hw

/-- With non-empty cells, the query map `Do(S) ↦ Do(π(S))` is injective, because `π` is injective
on sets of variables. -/
theorem queryInjective (h : A.IsConstructive) (hne : ∀ X, (A.cellOf X).Nonempty) :
    (A.toDownward h).QueryInjective := by
  intro X Y Z Z' q q' hq
  have hZ : A.cellSet Z = A.cellSet Z' := congrArg Sigma.fst hq
  have key : ∀ {S T : Set VH}, A.cellSet S = A.cellSet T → S ⊆ T := by
    intro S T hST X hX
    obtain ⟨y, hy⟩ := hne X
    have : y ∈ A.cellSet T := hST ▸ ⟨X, hX, hy⟩
    obtain ⟨X', hX', hy'⟩ := this
    have : X = X' := Option.some_injective _ ((hy : A.cell y = some X).symm.trans hy')
    exact this ▸ hX'
  have : Z = Z' := Set.Subset.antisymm (key hZ) (key hZ.symm)
  subst this
  cases q; cases q'; rfl

/-- **Corollary 26.** A constructive abstraction defines an upward abstraction between concrete
Do-interventions: the low-level query `Do(π(S) = s)` goes up to `Do(S = τ(s))`. We assume that
every cell is non-empty, which makes the paper's formula for `ω` a function. -/
noncomputable def toConcreteUpward (h : A.IsConstructive) (hne : ∀ X, (A.cellOf X).Nonempty) :
    UpwardAbstraction L.doModel.sharpModel H.doModel.sharpModel :=
  (A.toDownward h).toUpward (A.surjectiveOnSharp h) (A.queryInjective h hne)

end VariableAlignment

end DoQueries

/-! ## The identity alignment -/

namespace VariableAlignment

variable {V : Type u} {Val : V → Type v}

/-- The **identity alignment** of a model with itself: each variable is its own cell, and `τ_X`
reads the value of `X` unchanged. -/
def refl (M : OpenModel Val) : VariableAlignment M M where
  cell y := some y
  tau X c := c ⟨X, rfl⟩
  tau_surjective _ x :=
    ⟨fun y ↦ cast (congrArg Val (Option.some_injective _ y.property).symm) x, rfl⟩
  inputs_eq y := ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨_, hX, h⟩ ↦ Option.some_injective _ h ▸ hX⟩
  outputs_sub _ _ h hX := Option.some_injective _ h ▸ hX

variable (M : OpenModel Val)

/-- Under the identity alignment, the cells of a set of variables form that same set. -/
theorem refl_cellSet (S : Set V) : (refl M).cellSet S = S := by
  ext y
  constructor
  · rintro ⟨X, hX, h⟩
    exact Option.some_injective _ h ▸ hX
  · exact fun h ↦ ⟨y, h, rfl⟩

/-- Under the identity alignment, fixing the cells of `S` is fixing `S` to the values read by
`τ`. -/
theorem refl_fix (S : Set V) (a : Setting Val ((refl M).cellSet S)) :
    OpenModel.fix ((refl M).cellSet S) a = OpenModel.fix S ((refl M).tauSet S a) := by
  funext y
  by_cases hy : y ∈ S
  · have hcell : y ∈ (refl M).cellSet S := ⟨y, hy, rfl⟩
    rw [OpenModel.fix_of_mem _ hcell, OpenModel.fix_of_mem _ hy]
    rfl
  · rw [OpenModel.fix_of_not_mem _ (by rwa [refl_cellSet]), OpenModel.fix_of_not_mem _ hy]

/-- The identity alignment is a constructive abstraction of a model by itself, when every
non-input is an output. -/
theorem refl_isConstructive [∀ X, Nonempty (Val X)] (h : M.inputsᶜ ⊆ M.outputs) :
    (refl M).IsConstructive := by
  refine ⟨h, fun S _ i s ↦ ?_⟩
  funext X
  change M.run (OpenModel.fix ((refl M).cellSet M.inputs) i *
      OpenModel.fix ((refl M).cellSet S) s) X = _
  rw [refl_fix, refl_fix]
  rfl

end VariableAlignment

end CompositionalAbstraction.Causal
