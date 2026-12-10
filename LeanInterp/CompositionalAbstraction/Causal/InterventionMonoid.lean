import LeanInterp.CompositionalAbstraction.Causal.IsoConstructive
import LeanInterp.CompositionalAbstraction.Causal.QueryMonoid

/-!
# Composing Do-interventions (Lorenz and Tull, Appendix B, Examples 69 and Proposition 70)

Interventions can be applied one after the other. Appendix B asks whether abstractions respect
this way of composing interventions. `Causal/QueryMonoid.lean` holds Definition 68.

* **Examples 69.** (1) The abstract Do-queries `(O | V_in, Do(S))` combine by taking the union of
  the intervened sets, when the outputs agree. (2) The concrete Do-interventions form a monoid:
  `Do(X = x) • Do(Y = y) = Do(X = x, Y \ X = y)`, with unit `Do(∅)`. The left factor wins where
  both intervene. (3) Interventions closed under composition form a monoid.
* **Proposition 70.** The query map `π` of a constructive abstraction is a homomorphism, and so is
  the map `ω` of the upward abstraction it defines (Corollary 26). The map `ω` of an
  iso-constructive abstraction is a homomorphism too.

## Notation

* A **constructive abstraction** (Definition 24) has a disjoint variable alignment: each
  high-level variable `X` gets a cell `π(X)` of low-level variables, and `τ_X` reads a value of
  `X` off its cell. For a set `S` of high-level variables, `π(S)` is `A.cellSet S` and `τ_S` is
  `A.tauSet S`.
* A **Do-intervention on cells** `Do(π(S) = p)` (`CellDo`) fixes the cells of `S` to values `p`.
  Corollary 26 sends it up to `Do(S = τ(p))` (`CellDo.up`). This partial map from low-level to
  high-level interventions is `ω`.
* An **iso-constructive abstraction** (Definition 44, `IsoConstructive`) first re-describes the
  low-level model through a bijection `ρ` of its settings, and then abstracts constructively. A
  Do-intervention on the re-described model pulls back along `ρ` to a **distributed
  Do-intervention** `Ddo(π(S) = p, ρ)` on the original model.
* The paper writes composition of interventions as `σ ∘ σ'` or `σ • σ'`, and the left factor
  wins: it keeps the mechanisms of `σ` and adds those of `σ'` elsewhere. Lean writes it `σ * σ'`.
  Geiger et al.'s `Interventional` composes the other way: `I * J` applies `I` first and `J`
  second, so `J` wins. So the paper's `σ • σ'` acts as Geiger's `σ' * σ` (`ConcreteDo.act_mul`,
  `IsoConstructive.distributedAct_mul`).

The paper calls Proposition 70 "straightforward to verify" and omits the proof.

## Main declarations

* `doQueryUnion`, `VariableAlignment.cellSetHom`, `VariableAlignment.doQueryMap_union`:
  Example 69 (1) and Proposition 70 (a) for `π`.
* `OpenModel.ConcreteDo.instMonoid`, `ConcreteDo.act_mul`: Example 69 (2), (3).
* `VariableAlignment.concreteOmega`, `concreteOmega_isPartialHom`: Proposition 70 (a) for `ω`
  as the paper states it, on all low-level concrete Do-interventions.
* `VariableAlignment.CellDo.instMonoid`, `VariableAlignment.upHom`, `toLowHom`,
  `cellDoTransformation_omega_isPartialHom`: the same on Do-interventions on cells, the index set
  of the upward abstraction of Corollary 26.
* `IsoConstructive.toExact_omega_isPartialHom`, `IsoConstructive.distributedAct_mul`:
  Proposition 70 (b).
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction OpenModel

universe u

/-! ## Example 69 (1) and Proposition 70 (a) for abstract Do-queries -/

section Abstract

variable {V : Type u} {Val : V → Type u} (M : OpenModel Val)

/-- **Example 69 (1).** Two abstract Do-queries with the same inputs and outputs combine into the
Do-query that intervenes on the union: `(O | V_in, Do(S)) • (O | V_in, Do(T)) =
(O | V_in, Do(S ∪ T))`. The monoid part is the subsets of non-inputs under union. -/
def doQueryUnion {X S T Y : Set V} (q : M.doSignature.Query X S Y)
    (q' : M.doSignature.Query X T Y) : M.doSignature.Query X (S ∪ T) Y :=
  ⟨q.down.1, Set.union_subset q.down.2.1 q'.down.2.1, q.down.2.2⟩

end Abstract

namespace VariableAlignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

/-- `π` sends a union of high-level sets to the union of their cells. -/
theorem cellSet_union (S T : Set VH) : A.cellSet (S ∪ T) = A.cellSet S ∪ A.cellSet T := by
  ext y
  constructor
  · rintro ⟨X, hX | hX, hy⟩
    · exact Or.inl ⟨X, hX, hy⟩
    · exact Or.inr ⟨X, hX, hy⟩
  · rintro (⟨X, hX, hy⟩ | ⟨X, hX, hy⟩)
    · exact ⟨X, Or.inl hX, hy⟩
    · exact ⟨X, Or.inr hX, hy⟩

/-- `π` sends the empty set to the empty set. -/
theorem cellSet_empty : A.cellSet ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hX, _⟩ ↦ hX

/-- **Proposition 70 (a), the monoid part of `π`.** On the intervened sets, the query map of a
constructive abstraction is `S ↦ π(S)`, a homomorphism of the monoids of subsets under union. -/
def cellSetHom : SupBotHom (Set VH) (Set VL) where
  toFun := A.cellSet
  map_sup' := A.cellSet_union
  map_bot' := A.cellSet_empty

/-- **Proposition 70 (a) for `π`.** The query map `Do(S) ↦ Do(π(S))` of Theorem 25 sends the
union of two Do-queries to the union of their images. The types differ only by
`π(S ∪ T) = π(S) ∪ π(T)`, so we compare the queries together with their chosen inputs. -/
theorem doQueryMap_union {X S T Y : Set VH} (q : H.doSignature.Query X S Y)
    (q' : H.doSignature.Query X T Y) :
    (⟨_, A.doQueryMap (doQueryUnion H q q')⟩ :
      Σ Z, L.doSignature.Query (A.cellSet X) Z (A.cellSet Y)) =
      ⟨_, doQueryUnion L (A.doQueryMap q) (A.doQueryMap q')⟩ := by
  rw [Sigma.mk.injEq]
  exact ⟨A.cellSet_union S T, Subsingleton.helim (congrArg
    (fun Z ↦ L.doSignature.Query (A.cellSet X) Z (A.cellSet Y)) (A.cellSet_union S T)) _ _⟩

end VariableAlignment

/-! ## Example 69 (2): the monoid of concrete Do-interventions -/

/-- Merge two settings into a setting of the union: the left setting wins where both are
defined. -/
noncomputable def Setting.union {V : Type u} {Val : V → Type u} {S T : Set V}
    (a : Setting Val S) (b : Setting Val T) : Setting Val (S ∪ T) := by
  classical
  exact fun X ↦ if h : X.val ∈ S then a ⟨X, h⟩ else b ⟨X, X.property.resolve_left h⟩

section Union

variable {V : Type u} {Val : V → Type u} {S T : Set V} (a : Setting Val S) (b : Setting Val T)

/-- On the left set, the merged setting takes the left values. -/
theorem Setting.union_left {X : V} (hX : X ∈ S) (hU : X ∈ S ∪ T) :
    a.union b ⟨X, hU⟩ = a ⟨X, hX⟩ := by
  simp [Setting.union, hX]

/-- Outside the left set, the merged setting takes the right values. -/
theorem Setting.union_right {X : V} (hX : X ∉ S) (hT : X ∈ T) (hU : X ∈ S ∪ T) :
    a.union b ⟨X, hU⟩ = b ⟨X, hT⟩ := by
  simp [Setting.union, hX]

/-- Fixing a merged setting is fixing the right one and then the left one, in the order of Geiger
et al.'s partial settings (the later one wins). -/
theorem fix_union : fix (S ∪ T) (a.union b) = fix T b * fix S a := by
  funext X
  rw [PartialSetting.mul_apply]
  by_cases hS : X ∈ S
  · rw [fix_of_mem _ (Or.inl hS), fix_of_mem _ hS]
    simp [Setting.union, hS]
  · rw [fix_of_not_mem _ hS]
    by_cases hT : X ∈ T
    · rw [fix_of_mem _ (Or.inr hT), fix_of_mem _ hT]
      simp [Setting.union, hS]
    · rw [fix_of_not_mem _ (by simp [hS, hT]), fix_of_not_mem _ hT]
      rfl

end Union

namespace OpenModel.ConcreteDo

variable {V : Type u} {Val : V → Type u} {M : OpenModel Val}

/-- Two concrete Do-interventions are equal when they intervene on the same variables with the
same values. -/
theorem ext' {d e : M.ConcreteDo} (h : d.vars = e.vars)
    (hv : ∀ X (hd : X ∈ d.vars) (he : X ∈ e.vars), d.values ⟨X, hd⟩ = e.values ⟨X, he⟩) :
    d = e := by
  obtain ⟨S, hS, a⟩ := d
  obtain ⟨T, hT, b⟩ := e
  cases h
  congr
  funext X
  exact hv X X.property X.property

/-- **Example 69 (2).** The composite `Do(X = x) • Do(Y = y) = Do(X = x, Y \ X = y)`: intervene on
the union, keeping the left values where both intervene. -/
noncomputable instance : Mul M.ConcreteDo where
  mul d e := ⟨d.vars ∪ e.vars, Set.union_subset d.vars_nonInput e.vars_nonInput,
    d.values.union e.values⟩

/-- The unit of Example 69 (2) is the trivial intervention `Do(∅)`. -/
instance : One M.ConcreteDo := ⟨ConcreteDo.trivial M⟩

/-- The variables of a composite are the union of the variables. -/
@[simp] theorem mul_vars (d e : M.ConcreteDo) : (d * e).vars = d.vars ∪ e.vars := rfl

/-- The unit intervenes on nothing. -/
@[simp] theorem one_vars : (1 : M.ConcreteDo).vars = ∅ := rfl

/-- On the variables of the left factor, a composite takes the left values. -/
theorem mul_values_left (d e : M.ConcreteDo) {X : V} (hX : X ∈ d.vars)
    (hU : X ∈ (d * e).vars) : (d * e).values ⟨X, hU⟩ = d.values ⟨X, hX⟩ :=
  Setting.union_left _ _ hX _

/-- Outside the variables of the left factor, a composite takes the right values. -/
theorem mul_values_right (d e : M.ConcreteDo) {X : V} (hX : X ∉ d.vars) (hY : X ∈ e.vars)
    (hU : X ∈ (d * e).vars) : (d * e).values ⟨X, hU⟩ = e.values ⟨X, hY⟩ :=
  Setting.union_right _ _ hX hY _

/-- **Example 69 (2).** The concrete Do-interventions form a monoid under `•`, with unit `Do(∅)`. -/
noncomputable instance instMonoid : Monoid M.ConcreteDo where
  mul_assoc d e f := by
    refine ext' (Set.union_assoc _ _ _) fun X h₁ h₂ ↦ ?_
    by_cases hd : X ∈ d.vars
    · have hde : X ∈ (d * e).vars := Or.inl hd
      rw [mul_values_left _ _ hde, mul_values_left _ _ hd, mul_values_left _ _ hd]
    · by_cases he : X ∈ e.vars
      · have hde : X ∈ (d * e).vars := Or.inr he
        have hef : X ∈ (e * f).vars := Or.inl he
        rw [mul_values_left _ _ hde, mul_values_right _ _ hd he, mul_values_right _ _ hd hef,
          mul_values_left _ _ he]
      · have hf : X ∈ f.vars := by simpa [hd, he] using h₁
        have hde : X ∉ (d * e).vars := by simp [hd, he]
        have hef : X ∈ (e * f).vars := Or.inr hf
        rw [mul_values_right _ _ hde hf, mul_values_right _ _ hd hef, mul_values_right _ _ he hf]
  one_mul d := ext' (Set.empty_union _) fun X h he ↦
    mul_values_right _ _ (Set.notMem_empty X) he h
  mul_one d := ext' (Set.union_empty _) fun X h hd ↦ mul_values_left _ _ hd h

/-- The hard intervention of a concrete Do-intervention. -/
noncomputable def act (d : M.ConcreteDo) : Interventional Val := hard (fix d.vars d.values)

/-- **Examples 69 (2) and (3).** The composite `d • e` acts as Geiger's `act e * act d`: first `e`,
then `d`, so that `d` wins. So the concrete Do-interventions are closed under composition. -/
theorem act_mul (d e : M.ConcreteDo) : (d * e).act = e.act * d.act := by
  rw [act, act, act, hard_mul]
  exact congrArg hard (fix_union d.values e.values)

/-- The unit `Do(∅)` acts as the identity. -/
theorem act_one : (1 : M.ConcreteDo).act = 1 := by
  rw [act, fix_eq_one_of_empty one_vars, hard_one]

end OpenModel.ConcreteDo

/-! ## Proposition 70 (a) for `ω` -/

namespace VariableAlignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  {L : OpenModel ValL} {H : OpenModel ValH} {A : VariableAlignment L H}

/-- Two Do-interventions on cells are equal when they intervene on the same high-level variables
with the same low-level values. -/
theorem CellDo.ext' {σ τ : A.CellDo} (h : σ.vars = τ.vars)
    (hv : ∀ y (hσ : y ∈ A.cellSet σ.vars) (hτ : y ∈ A.cellSet τ.vars),
      σ.values ⟨y, hσ⟩ = τ.values ⟨y, hτ⟩) : σ = τ := by
  obtain ⟨S, hS, a⟩ := σ
  obtain ⟨T, hT, b⟩ := τ
  cases h
  congr
  funext y
  exact hv y y.property y.property

/-- The composite of Do-interventions on cells: intervene on the union `S ∪ T`, with the values
of the left intervention on `π(S)` and of the right one on the rest of `π(T)`. -/
noncomputable instance : Mul A.CellDo where
  mul σ τ := ⟨σ.vars ∪ τ.vars, Set.union_subset σ.vars_nonInput τ.vars_nonInput,
    (σ.values.union τ.values).restrict (A.cellSet_union _ _).le⟩

/-- The unit is the trivial Do-intervention on cells. -/
instance : One A.CellDo := ⟨A.trivialCellDo⟩

/-- The value of a composite at a low-level variable of `π(S)` is the left value. -/
theorem CellDo.mul_values_left (σ τ : A.CellDo) {y : VL} (hy : y ∈ A.cellSet σ.vars)
    (hU : y ∈ A.cellSet (σ * τ).vars) : (σ * τ).values ⟨y, hU⟩ = σ.values ⟨y, hy⟩ :=
  Setting.union_left _ _ hy _

/-- The value of a composite at a low-level variable outside `π(S)` is the right value. -/
theorem CellDo.mul_values_right (σ τ : A.CellDo) {y : VL} (hy : y ∉ A.cellSet σ.vars)
    (hT : y ∈ A.cellSet τ.vars) (hU : y ∈ A.cellSet (σ * τ).vars) :
    (σ * τ).values ⟨y, hU⟩ = τ.values ⟨y, hT⟩ :=
  Setting.union_right _ _ hy hT _

/-- The Do-interventions on cells form a monoid. -/
noncomputable instance CellDo.instMonoid : Monoid A.CellDo where
  mul_assoc σ τ ν := by
    refine CellDo.ext' (Set.union_assoc _ _ _) fun y h₁ _ ↦ ?_
    by_cases hσ : y ∈ A.cellSet σ.vars
    · rw [CellDo.mul_values_left _ _ (A.cellSet_mono Set.subset_union_left hσ),
        CellDo.mul_values_left _ _ hσ, CellDo.mul_values_left _ _ hσ]
    · by_cases hτ : y ∈ A.cellSet τ.vars
      · have hστ : y ∈ A.cellSet (σ * τ).vars := A.cellSet_mono Set.subset_union_right hτ
        rw [CellDo.mul_values_left _ _ hστ, CellDo.mul_values_right _ _ hσ hτ,
          CellDo.mul_values_right _ _ hσ (A.cellSet_mono Set.subset_union_left hτ),
          CellDo.mul_values_left _ _ hτ]
      · have hν : y ∈ A.cellSet ν.vars := by
          have h₁' : y ∈ A.cellSet ((σ.vars ∪ τ.vars) ∪ ν.vars) := h₁
          rw [A.cellSet_union, A.cellSet_union] at h₁'
          rcases h₁' with (h | h) | h
          exacts [absurd h hσ, absurd h hτ, h]
        have hστ : y ∉ A.cellSet (σ * τ).vars := by
          change y ∉ A.cellSet (σ.vars ∪ τ.vars)
          rw [A.cellSet_union]
          simp [hσ, hτ]
        rw [CellDo.mul_values_right _ _ hστ hν,
          CellDo.mul_values_right _ _ hσ (A.cellSet_mono Set.subset_union_right hν),
          CellDo.mul_values_right _ _ hτ hν]
  one_mul σ := CellDo.ext' (Set.empty_union _) fun y h hσ ↦ by
    have hy : y ∉ A.cellSet (1 : A.CellDo).vars := fun hy ↦ by
      obtain ⟨_, hX, _⟩ := hy
      exact hX
    exact CellDo.mul_values_right _ _ hy hσ h
  mul_one σ := CellDo.ext' (Set.union_empty _) fun y h hσ ↦ CellDo.mul_values_left _ _ hσ h

/-- A low-level variable in the cell of `X` lies in `π(S)` exactly when `X ∈ S`, because cells are
disjoint. -/
theorem mem_cellSet_iff_of_cell {S : Set VH} {y : VL} {X : VH} (hy : A.cell y = some X) :
    y ∈ A.cellSet S ↔ X ∈ S := by
  constructor
  · rintro ⟨X', hX', hy'⟩
    rw [hy] at hy'
    exact Option.some_injective _ hy' ▸ hX'
  · exact fun hX ↦ ⟨X, hX, hy⟩

/-- **Proposition 70 (a) for `ω`.** The map `Do(π(S) = p) ↦ Do(S = τ(p))` of Corollary 26 is a
monoid homomorphism: on the variables of `S` a composite reads the left values, and each
high-level variable is read off its own cell. -/
noncomputable def upHom : A.CellDo →* H.ConcreteDo where
  toFun σ := σ.up
  map_one' := A.trivialCellDo_up
  map_mul' σ τ := by
    refine ConcreteDo.ext' rfl fun X hd he ↦ ?_
    by_cases hX : X ∈ σ.vars
    · rw [ConcreteDo.mul_values_left _ _ hX he]
      exact congrArg (A.tau X) (funext fun y ↦ CellDo.mul_values_left _ _ _ _)
    · have hY : X ∈ τ.vars := hd.resolve_left hX
      rw [ConcreteDo.mul_values_right _ _ hX hY he]
      exact congrArg (A.tau X) (funext fun y ↦ CellDo.mul_values_right _ _
        (fun h ↦ hX ((mem_cellSet_iff_of_cell y.property).1 h)) _ _)

/-- The low-level concrete Do-intervention `Do(π(S) = p)` of a Do-intervention on cells. -/
def CellDo.toLow (σ : A.CellDo) : L.ConcreteDo :=
  ⟨A.cellSet σ.vars, A.cellSet_nonInputs σ.vars_nonInput, σ.values⟩

/-- Reading a Do-intervention on cells as a low-level concrete Do-intervention is a monoid
homomorphism. -/
noncomputable def toLowHom : A.CellDo →* L.ConcreteDo where
  toFun := CellDo.toLow
  map_one' := ConcreteDo.ext' A.cellSet_empty fun _ h ↦ absurd h fun ⟨_, hX, _⟩ ↦ hX
  map_mul' σ τ := by
    refine ConcreteDo.ext' (A.cellSet_union _ _) fun y hd he ↦ ?_
    change (σ * τ).values ⟨y, hd⟩ = Setting.union σ.values τ.values ⟨y, he⟩
    rfl

/-- The action of a Do-intervention on cells is the action of its low-level intervention. -/
theorem cellDoAct_eq (σ : A.CellDo) : A.cellDoAct σ = σ.toLow.act := rfl

/-- With non-empty cells, a low-level intervention `Do(π(S) = p)` determines `S` and `p`. -/
theorem toLowHom_injective (hne : ∀ X, (A.cellOf X).Nonempty) :
    Function.Injective (toLowHom (A := A)) := by
  -- A non-empty cell tells whether its variable was intervened on.
  have hsub : ∀ {S T : Set VH}, A.cellSet S = A.cellSet T → S ⊆ T := fun hST X hX ↦ by
    obtain ⟨y, hy⟩ := hne X
    exact (mem_cellSet_iff_of_cell hy).1 (hST ▸ (mem_cellSet_iff_of_cell hy).2 hX)
  intro σ τ h
  have hvars : A.cellSet σ.vars = A.cellSet τ.vars := congrArg OpenModel.ConcreteDo.vars h
  have hST : σ.vars = τ.vars := Set.Subset.antisymm (hsub hvars) (hsub hvars.symm)
  obtain ⟨S, hS, a⟩ := σ
  obtain ⟨T, hT, b⟩ := τ
  cases hST
  cases h
  rfl

open Classical in
/-- **The map `ω : Do(V_L) → Do(V_H)` of Proposition 70 (a)**, on all low-level concrete
Do-interventions, as in the paper. It sends `Do(π(S) = p)` to `Do(S = τ(p))` and is undefined on
the other low-level interventions. -/
noncomputable def concreteOmega (d : L.ConcreteDo) : Option H.ConcreteDo :=
  if h : ∃ σ, toLowHom (A := A) σ = d then some (upHom h.choose) else none

/-- **Proposition 70 (a) for `ω`, as the paper states it.** The partial map `ω` on all low-level
concrete Do-interventions is a partial homomorphism. Beyond the paper we assume that every cell is
non-empty, so that `Do(π(S) = p)` determines `S` and `ω` is well defined. -/
theorem concreteOmega_isPartialHom (hne : ∀ X, (A.cellOf X).Nonempty) :
    IsPartialHom (concreteOmega (A := A)) :=
  isPartialHom_of_injective _ _ (toLowHom_injective hne)

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- **Proposition 70 (a), on the index set of Corollary 26.** The upward abstraction of
Corollary 26 is indexed by Do-interventions on cells, and its map `ω` is a homomorphism there. -/
theorem cellDoTransformation_omega_isPartialHom (h : A.IsConstructive) :
    IsPartialHom (M := A.CellDo) (N := H.ConcreteDo) (cellDoTransformation h).omega :=
  isPartialHom_of_monoidHom upHom

end VariableAlignment

/-! ## Proposition 70 (b) -/

namespace IsoConstructive

variable {VL VM VH : Type u} {ValL : VL → Type u} {ValM : VM → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValM X)] [∀ X, Nonempty (ValH X)]
  {L : OpenModel ValL} {H : OpenModel ValH} {ρ : TotalSetting ValL ≃ TotalSetting ValM}
  {Win : Set VM} {s : SplitIso L.inputs Win ρ} (D : IsoConstructive L H ρ s)

/-- **Proposition 70 (b).** The overall upward abstraction of an iso-constructive abstraction has a
homomorphism as its map `ω`: `Ddo(π(S) = p, ρ) ↦ Do(S = τ(p))` respects composition and units. -/
theorem toExact_omega_isPartialHom :
    IsPartialHom (M := D.alignment.CellDo) (N := H.ConcreteDo) D.toExact.omega :=
  isPartialHom_of_monoidHom (VariableAlignment.upHom (A := D.alignment))

omit [∀ X, Nonempty (ValL X)] in
/-- The distributed Do-interventions compose as their indices: `σ • τ` acts as Geiger's
`act τ * act σ`, so the distributed Do-interventions are closed under composition. -/
theorem distributedAct_mul (σ τ : D.alignment.CellDo) :
    D.distributedAct (σ * τ) = D.distributedAct τ * D.distributedAct σ := by
  rw [distributedAct, distributedAct, distributedAct,
    distributedDo_mul L ρ s (D.cellDo_fix_inputs τ)]
  congr 1
  have h := congrArg (fun d : (L.induce D.respects).ConcreteDo ↦ fix d.vars d.values)
    ((VariableAlignment.toLowHom (A := D.alignment)).map_mul σ τ)
  exact h.trans (fix_union _ _)

end IsoConstructive

end CompositionalAbstraction.Causal
