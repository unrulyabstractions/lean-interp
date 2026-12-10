import LeanInterp.CompositionalAbstraction.Causal.Bridge

/-!
# Interchange abstraction (Lorenz and Tull, Sections 3.2.4 and 5.3)

An **interchange intervention** sets some variables to the values they take when the model runs
on other inputs. Given disjoint sets `S_1, ..., S_n` of non-input variables and source inputs
`x_1, ..., x_n`, it is the Do-intervention `Do(S_j = M⃗ ∘ x_j)` (Section 3.2.4). The **interchange
query** `Inc(S_1, ..., S_n)` takes a base input and the `n` source inputs, performs this
intervention on the base run, and returns the outputs (Equation (12)).

**Interchange abstraction** (Definition 28) asks the abstraction to commute with interchange
queries (Equation (25)). It is weaker than constructive abstraction (Remark 31), because the
values written into `π(S_j)` must be values that the low-level model actually produces.

## How we encode the sets `S_j`

We give the disjoint sets `S_1, ..., S_n` by a **target map** `t : V → Option (Fin n)`, with
`S_j = {X | t X = some j}`. Disjointness is then automatic. This is also how Geiger et al.'s
`interchangeIntervention` takes its targets, and `OpenModel.interchange_eq` shows the two
interventions are the same. On the low level the sets `π(S_j)` have target map `y ↦ t (cell y)`
(`VariableAlignment.lowTargets`).

## How we encode the types of `Inc(V)`

The paper's types are lists of variables. Its queries `Inc(S_1, ..., S_n)` go from `n + 1` copies
of `V_in` to a set of outputs. We use the two kinds of type that these queries need: a set of
variables `vars S`, answered by `⟦S⟧`, and `n` copies of a set `copies A n`, answered by
`⟦A⟧^n`. As in Section 3.2.3 we split the domain into the ordinary input `V_in` and the chosen
input `V_in^n` of source inputs, which is what Proposition 18 needs.

## Main declarations

* `OpenModel.interchange`, `OpenModel.incChannel`: Section 3.2.4 and Equation (12).
* `OpenModel.interchange_eq`: the same intervention as Geiger et al.'s `interchangeIntervention`.
* `VariableAlignment.IsInterchange`: Definition 28.
* `VariableAlignment.IsConstructive.isInterchange`: Remark 31, constructive implies interchange.
* `OpenModel.incSignature`, `OpenModel.incModel`: the abstract interchange queries `Inc(V)`.
* `VariableAlignment.isInterchange_iff_downward`, `VariableAlignment.incDownward`: Proposition 29.
* `VariableAlignment.toInterchangeUpward`: Corollary 30.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction OpenModel

universe u v

/-! ## Interchange interventions -/

namespace OpenModel

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)] (M : OpenModel Val)

/-- **An interchange intervention** `Inc(S_j, x_j)_{j=1}^n = Do(S_j = M⃗ ∘ x_j)_{j=1}^n`
(Section 3.2.4). Each variable `y` with `t y = some j` is set to its value in the run of `M` on the
source input `x_j`, given as a setting of the input set `A`. -/
noncomputable def interchange (A : Set V) {n : ℕ} (t : V → Option (Fin n))
    (x : Fin n → Setting Val A) : PartialSetting Val :=
  fun y ↦ (t y).map fun j ↦ M.run (fix A (x j)) y

/-- **Bridge to Geiger et al.** The interchange intervention of Lorenz and Tull is the
interchange intervention of Geiger et al. (their Definition 35, `interchangeIntervention`), with
sources the hard interventions that fix the inputs to `x_j`. -/
theorem interchange_eq (A : Set V) {n : ℕ} (t : V → Option (Fin n))
    (x : Fin n → Setting Val A) :
    M.interchange A t x = interchangeIntervention M.model (fun j ↦ fix A (x j)) t := rfl

/-- **The interchange channel** `⟦Inc(S_1, ..., S_n)⟧` (Equation (12)): fix the inputs `A` to the
base input, perform the interchange intervention with source inputs on `B` (normally `B = A`),
solve, and read `O`. -/
noncomputable def incChannel (A B O : Set V) {n : ℕ} (t : V → Option (Fin n))
    (p : Setting Val A × (Fin n → Setting Val B)) : Setting Val O :=
  fun Y ↦ M.run (fix A p.1 * M.interchange B t p.2) Y

omit [∀ X, Nonempty (Val X)] in
/-- A partial setting that fixes exactly the variables of `S` is `fix S` of its own values. -/
theorem eq_fix_of_isSome {p : PartialSetting Val} {S : Set V}
    (h : ∀ y, y ∈ S ↔ (p y).isSome) :
    p = fix S (fun y ↦ (p y).get ((h y).1 y.property)) := by
  apply PartialSetting.ext
  intro y
  by_cases hy : y ∈ S
  · rw [fix_of_mem _ hy]
    exact (Option.some_get _).symm
  · rw [fix_of_not_mem _ hy]
    exact Option.not_isSome_iff_eq_none.1 fun h' ↦ hy ((h y).2 h')

omit [∀ X, Nonempty (Val X)] in
/-- Fixing an empty set of variables changes nothing. -/
theorem mul_fix_of_empty (p : PartialSetting Val) {B : Set V} (hB : ∀ y, y ∉ B)
    (b : Setting Val B) : p * fix B b = p := by
  apply PartialSetting.ext
  intro y
  rw [PartialSetting.mul_apply, fix_of_not_mem _ (hB y)]
  rfl

end OpenModel

/-! ## Definition 28 and Remark 31 -/

namespace VariableAlignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

/-- The low-level target map: `π(S_j) = {y | t (cell y) = some j}`. -/
def lowTargets {n : ℕ} (t : VH → Option (Fin n)) : VL → Option (Fin n) :=
  fun y ↦ (A.cell y).bind t

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- With non-empty cells, the low-level target map determines the high-level one. -/
theorem lowTargets_injective (hne : ∀ X, (A.cellOf X).Nonempty) {n : ℕ} :
    Function.Injective (A.lowTargets (n := n)) := by
  intro t t' h
  funext X
  obtain ⟨y, hy⟩ := hne X
  have := congrFun h y
  simp only [lowTargets, show A.cell y = some X from hy, Option.bind_some] at this
  exact this

/-- **Definition 28 (interchange abstraction).** For every family of disjoint sets
`S_1, ..., S_n` of high-level non-inputs (a target map `t` that avoids the inputs), every base
input `i` and all source inputs `x_j` of the low-level model, Equation (25) holds: abstracting
the low-level interchange run with targets `π(S_j)` gives the high-level interchange run with
targets `S_j`, base input `τ(i)` and source inputs `τ(x_j)`. -/
def IsInterchange : Prop :=
  ∀ (n : ℕ) (t : VH → Option (Fin n)), (∀ X ∈ H.inputs, t X = none) →
    ∀ (i : Setting ValL (A.cellSet H.inputs)) (x : Fin n → Setting ValL (A.cellSet H.inputs)),
      A.tauSet H.outputs (L.incChannel (A.cellSet H.inputs) (A.cellSet H.inputs)
          (A.cellSet H.outputs) (A.lowTargets t) (i, x)) =
        H.incChannel H.inputs H.inputs H.outputs t
          (A.tauSet H.inputs i, fun j ↦ A.tauSet H.inputs (x j))

/-- **Remark 31: constructive abstraction implies interchange abstraction.** An interchange
intervention is a Do-intervention on `π(S)`, with `S` the union of the `S_j`, whose values come
from low-level runs. By Equation (21) with `S = ∅`, these values abstract to the values of the
high-level runs, so Equation (21) for `S` gives Equation (25). -/
theorem IsConstructive.isInterchange {A : VariableAlignment L H} (h : A.IsConstructive) :
    A.IsInterchange := by
  intro n t ht i x
  -- The high-level targets `S` and the low-level ones `π(S)`.
  set S : Set VH := {X | (t X).isSome} with hSdef
  have hS : S ⊆ H.inputsᶜ := fun X hX hin ↦ by
    simp only [hSdef, Set.mem_ofPred_eq, ht X hin, Option.isSome_none] at hX
    exact Bool.false_ne_true hX
  have hlow : ∀ y, y ∈ A.cellSet S ↔
      (L.interchange (A.cellSet H.inputs) (A.lowTargets t) x y).isSome := by
    intro y
    simp only [interchange, Option.isSome_map, lowTargets]
    constructor
    · rintro ⟨X, hX, hy⟩
      rw [hy]
      exact hX
    · intro hy
      cases hc : A.cell y with
      | none => rw [hc] at hy; exact absurd hy (by simp)
      | some X => rw [hc] at hy; exact ⟨X, hy, hc⟩
  have hhigh : ∀ X, X ∈ S ↔ (H.interchange H.inputs t
      (fun j ↦ A.tauSet H.inputs (x j)) X).isSome := by
    intro X
    simp [interchange, hSdef]
  -- Rewrite both interchange interventions as Do-interventions on `π(S)` and `S`.
  unfold OpenModel.incChannel
  rw [eq_fix_of_isSome hlow, eq_fix_of_isSome hhigh]
  -- The values written into `S` at the high level are the abstracted low-level values.
  have hvals : (fun X : S ↦ (H.interchange H.inputs t (fun j ↦ A.tauSet H.inputs (x j)) X).get
      ((hhigh X).1 X.property)) = A.tauSet S (fun y ↦
        (L.interchange (A.cellSet H.inputs) (A.lowTargets t) x y).get
          ((hlow y).1 y.property)) := by
    funext ⟨X, hX⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hX
    have hempty : ∀ z, z ∉ A.cellSet (∅ : Set VH) := fun z ⟨Z, hZ, _⟩ ↦ Set.notMem_empty Z hZ
    have hcomm := h.commutes_at (Set.empty_subset _) (x j)
      (fun z ↦ absurd z.property (hempty z)) (h.nonInputs_sub_outputs (hS hX))
    rw [mul_fix_of_empty _ hempty, mul_fix_of_empty _ Set.notMem_empty] at hcomm
    rw [Option.get_of_eq_some _ (show H.interchange H.inputs t _ X =
      some (H.run (fix H.inputs (A.tauSet H.inputs (x j))) X) by simp [interchange, hj]), ← hcomm]
    simp only [CellAlignment.tauSet]
    congr 1
    funext y
    rw [Option.get_of_eq_some _ (show L.interchange _ (A.lowTargets t) x y =
      some (L.run (fix _ (x j)) y) by
        simp [interchange, lowTargets, show A.cell y = some X from y.property, hj])]
  rw [hvals]
  exact h.commutes S hS i _

end VariableAlignment

/-! ## The abstract interchange queries `Inc(V)` and Proposition 29 -/

/-- The query types used by interchange queries: a set of variables `vars S`, answered by `⟦S⟧`,
or `n` copies of a set `copies A n`, answered by `⟦A⟧^n`. -/
inductive IncType (V : Type u)
  /-- A set of variables. -/
  | vars (S : Set V)
  /-- `n` copies of a set of variables. -/
  | copies (A : Set V) (n : ℕ)

namespace OpenModel

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)] (M : OpenModel Val)

/-- The **abstract interchange queries** `Inc(V)` (Section 3.2.4), with the source inputs as the
chosen input. A query `Inc(S_1, ..., S_n) : V_in ⊗ V_in^n → O` is a target map `t` that avoids
the inputs, for a set `O` of outputs. -/
def incSignature : ParamQuerySignature where
  Ty := IncType V
  Query X Z Y := match X, Z, Y with
    | .vars X, .copies A n, .vars Y =>
      {t : V → Option (Fin n) // A = X ∧ X = M.inputs ∧ (∀ v ∈ M.inputs, t v = none) ∧
        Y ⊆ M.outputs}
    | _, _, _ => PEmpty

/-- The objects of the interchange-query model. -/
def incObj : IncType V → Type u
  | .vars S => Setting Val S
  | .copies A n => Fin n → Setting Val A

/-- **The model of abstract interchange queries** in the category of functions (Equation (12)):
the query `Inc(S_1, ..., S_n)` with outputs `O` is the interchange channel. -/
noncomputable def incModel : ParamQueryModel M.incSignature (Type u) where
  obj := incObj (Val := Val)
  sem {X Z Y} q := match X, Z, Y, q with
    | .vars X, .copies B _, .vars Y, q => TypeCat.ofHom (M.incChannel X B Y q.val)

/-- The answer to an interchange query is the interchange channel. -/
theorem incModel_sem {X B Y : Set V} {n : ℕ}
    (q : M.incSignature.Query (.vars X) (.copies B n) (.vars Y)) :
    M.incModel.sem q = TypeCat.ofHom (M.incChannel X B Y q.val) := rfl

end OpenModel

namespace VariableAlignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

/-- The map `π` on interchange-query types: `vars S ↦ vars π(S)` and `copies B n ↦ copies π(B) n`.
-/
def incTypeMap : IncType VH → IncType VL
  | .vars S => .vars (A.cellSet S)
  | .copies B n => .copies (A.cellSet B) n

/-- The abstraction maps on interchange-query types: `τ_S`, and `τ_B` on each copy. -/
def incTau : ∀ X : IncType VH, L.incModel.obj (A.incTypeMap X) ⟶ H.incModel.obj X
  | .vars S => TypeCat.ofHom (A.tauSet S)
  | .copies B _ => TypeCat.ofHom fun x j ↦ A.tauSet B (x j)

/-- The type alignment that a disjoint variable alignment induces on interchange-query models. -/
def incTypeAlignment : TypeAlignment L.incModel.obj H.incModel.obj where
  typeMap := A.incTypeMap
  tau := A.incTau
  tau_epi
    | .vars S => (types_epi_iff _).2 (A.tauSet_surjective S)
    | .copies B _ => (types_epi_iff _).2 fun y ↦
        ⟨fun j ↦ (A.tauSet_surjective B (y j)).choose,
          funext fun j ↦ (A.tauSet_surjective B (y j)).choose_spec⟩
  tau_deterministic _ := inferInstance

/-- **The query map of Equation (26)**: `Inc(S_1, ..., S_n) ↦ Inc(π(S_1), ..., π(S_n))`, with the
outputs `O` going to `π(O)`. -/
def incQueryMap : ∀ {X Z Y : IncType VH}, H.incSignature.Query X Z Y →
    L.incSignature.Query (A.incTypeMap X) (A.incTypeMap Z) (A.incTypeMap Y)
  | .vars _, .copies _ _, .vars _, q =>
    ⟨A.lowTargets q.val, by rw [q.property.1], by rw [q.property.2.1, A.cellSet_inputs],
      fun y hy ↦ by
        obtain ⟨X, hX, hyX⟩ := (A.inputs_eq y).1 hy
        simp only [lowTargets, hyX, Option.bind_some]
        exact q.property.2.2.1 X hX,
      (A.cellSet_mono q.property.2.2.2).trans A.cellSet_outputs_subset⟩
  | .vars _, .vars _, _, q => PEmpty.elim q
  | .vars _, .copies _ _, .copies _ _, q => PEmpty.elim q
  | .copies _ _, _, _, q => PEmpty.elim q

/-- `τ` at a set of variables is `τ_S`. -/
theorem incTau_vars (S : Set VH) :
    A.incTypeAlignment.tau (.vars S) = TypeCat.ofHom (A.tauSet S) := rfl

/-- `τ` at `n` copies of a set of variables is `τ_B` on each copy. -/
theorem incTau_copies (B : Set VH) (n : ℕ) :
    A.incTypeAlignment.tau (.copies B n) = TypeCat.ofHom fun (x : Fin n → Setting ValL
      (A.cellSet B)) j ↦ A.tauSet B (x j) := rfl

omit [∀ X, Nonempty (ValH X)] in
/-- The low-level answer to the translated query is the low-level interchange channel with the
translated targets. -/
theorem incModel_sem_incQueryMap {Y : Set VH} {n : ℕ}
    (q : H.incSignature.Query (.vars H.inputs) (.copies H.inputs n) (.vars Y)) :
    L.incModel.sem (A.incQueryMap q) = TypeCat.ofHom (L.incChannel (A.cellSet H.inputs)
      (A.cellSet H.inputs) (A.cellSet Y) (A.lowTargets q.val)) := rfl

/-- Consistency (15) for one interchange query: the abstracted low-level interchange run equals
the high-level interchange run on abstracted inputs, at the outputs `Y`. -/
theorem incConsistent_iff {Y : Set VH} {n : ℕ}
    (q : H.incSignature.Query (.vars H.inputs) (.copies H.inputs n) (.vars Y)) :
    (L.incModel.sem (A.incQueryMap q) ≫ A.incTypeAlignment.tau (.vars Y) =
      (A.incTypeAlignment.tau (.vars H.inputs) ⊗ₘ A.incTypeAlignment.tau (.copies H.inputs n)) ≫
        H.incModel.sem q) ↔
    ∀ (i : Setting ValL (A.cellSet H.inputs)) (x : Fin n → Setting ValL (A.cellSet H.inputs)),
      A.tauSet Y (L.incChannel (A.cellSet H.inputs) (A.cellSet H.inputs) (A.cellSet Y)
          (A.lowTargets q.val) (i, x)) =
        H.incChannel H.inputs H.inputs Y q.val
          (A.tauSet H.inputs i, fun j ↦ A.tauSet H.inputs (x j)) := by
  rw [incModel_sem_incQueryMap, OpenModel.incModel_sem, incTau_vars, incTau_vars, incTau_copies]
  constructor
  · intro h i x
    have h' := ConcreteCategory.congr_hom h
      (show Setting ValL (A.cellSet H.inputs) × (Fin n → Setting ValL (A.cellSet H.inputs))
        from (i, x))
    exact h'
  · intro h
    ext ⟨i, x⟩
    exact h i x

/-- **Proposition 29.** A disjoint variable alignment is an interchange abstraction exactly when
the induced type alignment, with the query map `Inc(S_1, ..., S_n) ↦ Inc(π(S_1), ..., π(S_n))` of
Equation (26), is a downward abstraction between the models of `Inc(V_L)` and `Inc(V_H)`. (The
conditions `π(V_H^in) = V_L^in` and `π(V_H^{in⊥}) ⊆ V_L^{in⊥}` of the paper hold for every disjoint
variable alignment here: `cellSet_inputs`, `cellSet_nonInputs`.) -/
theorem isInterchange_iff_downward :
    A.IsInterchange ↔ ∀ {X Z Y : IncType VH} (q : H.incSignature.Query X Z Y),
      L.incModel.sem (A.incQueryMap q) ≫ A.incTypeAlignment.tau Y =
        (A.incTypeAlignment.tau X ⊗ₘ A.incTypeAlignment.tau Z) ≫ H.incModel.sem q := by
  constructor
  · intro h X Z Y q
    match X, Z, Y, q with
    | .vars X, .copies B n, .vars Y, ⟨t, hB, hX, ht, hY⟩ =>
      subst hB hX
      refine (A.incConsistent_iff ⟨t, rfl, rfl, ht, hY⟩).2 fun i x ↦ ?_
      funext ⟨Y', hY'⟩
      exact congrFun (h n t ht i x) ⟨Y', hY hY'⟩
    | .vars _, .vars _, _, q => exact PEmpty.elim q
    | .vars _, .copies _ _, .copies _ _, q => exact PEmpty.elim q
    | .copies _ _, _, _, q => exact PEmpty.elim q
  · intro h n t ht i x
    exact (A.incConsistent_iff ⟨t, rfl, rfl, ht, subset_rfl⟩).1 (h _) i x

/-- **Proposition 29, the downward abstraction.** An interchange abstraction as a downward
abstraction between the models of abstract interchange queries. -/
noncomputable def incDownward (h : A.IsInterchange) :
    ParamDownwardAbstraction L.incModel H.incModel where
  toTypeAlignment := A.incTypeAlignment
  queryMap q := A.incQueryMap q
  consistent q := (A.isInterchange_iff_downward.1 h) q

/-- With non-empty cells, the query map of Equation (26) is injective, as Proposition 18 needs. -/
theorem incQueryInjective (h : A.IsInterchange) (hne : ∀ X, (A.cellOf X).Nonempty) :
    (A.incDownward h).QueryInjective := by
  intro X Y Z Z' q q' hq
  match X, Y, Z, Z', q, q', hq with
  | .vars X, .vars Y, .copies B n, .copies B' n', ⟨t, hB, hX, ht, hY⟩, ⟨t', hB', hX', ht', hY'⟩,
      hq =>
    subst hB hB'
    have hn : n = n' := by
      have := congrArg Sigma.fst hq
      injection this
    subst hn
    have hval := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hq).2)
    simp only [incDownward, incQueryMap] at hval
    obtain rfl := A.lowTargets_injective hne hval
    rfl
  | .vars _, _, .vars _, _, q, _, _ => exact PEmpty.elim q
  | .vars _, .copies _ _, .copies _ _, _, q, _, _ => exact PEmpty.elim q
  | .copies _ _, _, _, _, q, _, _ => exact PEmpty.elim q
  | .vars _, .vars _, .copies _ _, .vars _, _, q', _ => exact PEmpty.elim q'

/-- **Corollary 30.** An interchange abstraction with non-empty cells defines an upward
abstraction between concrete interchange queries: by Proposition 18, the low-level query
`Inc(π(S_j), x_j)` goes up to `Inc(S_j, τ ∘ x_j)`. The paper's proof applies Proposition 18 with
chosen input `S_1 ⊗ ... ⊗ S_n`; we use the source inputs `V_in^n` instead (see STATUS.md). -/
noncomputable def toInterchangeUpward (h : A.IsInterchange) (hne : ∀ X, (A.cellOf X).Nonempty) :
    UpwardAbstraction L.incModel.sharpModel H.incModel.sharpModel :=
  (A.incDownward h).toUpward (A.incDownward h).surjectiveOnSharp_types (A.incQueryInjective h hne)

end VariableAlignment

end CompositionalAbstraction.Causal
