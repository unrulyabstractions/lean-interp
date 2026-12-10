import LeanInterp.CompositionalAbstraction.Causal.Counterfactual
import LeanInterp.CompositionalAbstraction.Semantics.FStoch

/-!
# Counterfactual abstraction as a downward and an upward abstraction (Lorenz and Tull, Section 5.4)

`Counterfactual.lean` states counterfactual abstraction (Definition 35) pointwise, with `PMF`.
This file reads the same data in the Markov category `DStoch` of discrete stochastic maps
(`Semantics/FStoch.lean`), where the paper's statements live.

* The signature `L3(E)` of **counterfactual queries** has as types the lists of sets of variables.
  A query `Y_1 | S_1, ..., Y_m | S_m` has inputs `S_1, ..., S_m` and outputs `Y_1, ..., Y_m`.
  An FCM answers it by the channel `cfChannel` of Equation (30) (`FCM.cfModel`).
* **Proposition 36.** A counterfactual abstraction is exactly a downward abstraction between these
  query models whose query map is Equation (32): `π(Y_1 | S_1, ...) = π(Y_1) | π(S_1), ...`
  (`isCounterfactual_iff_downward`).
* **Corollary 37.** With non-empty cells, a counterfactual abstraction gives an upward abstraction
  between **concrete** counterfactual queries `Y_1 | s_1, ..., Y_m | s_m`, which fix the inputs to
  sharp states. Its map is Equation (33): `ω(π(Y_1) | s_1, ...) = Y_1 | τ ∘ s_1, ...`. We obtain
  it from Proposition 18 (`IsCounterfactual.toConcreteUpward`,
  `IsCounterfactual.toConcreteUpward_omega`), as the paper's alternative proof does.
* **Corollary 38.** For a collection `Q` of concrete high-level counterfactual queries, Q-τ
  consistency holds exactly when `(π, τ)` with `ω` from Equation (33), restricted to `Q`, satisfies
  the conditions of an upward abstraction onto `Q` (`qTauConsistent_iff_determinesUpwardOn`,
  `DeterminesUpwardOn.toUpward`).

Corollaries 37 and 38 assume that every cell `π(X)` is non-empty, beyond the paper. Without it,
`π` need not be injective on sets of variables and Equation (33) is not a function (finding 1 of
STATUS.md).

## Encoding

A list of `m` sets of variables is a pair `⟨m, S⟩` with `S : Fin m → Set V`. Its object in
`DStoch` is `∏_j ⟦S_j⟧`, the settings of every set in the list. A counterfactual query is the
single constructor of the inductive family `CFQuery`: there is exactly one query between two lists
of the same length. So the query map (32) is forced, as in Theorem 25.

For Proposition 18 a query needs a chosen input. A concrete counterfactual query has no ordinary
input: its whole input `S_1, ..., S_m` is the chosen input `Z_Q`, as in the paper's proof of
Corollary 37. So `CFParamQuery` has ordinary input the empty list.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory MonoidalCategory CausalAbstraction OpenModel

universe u

/-! ## The signature `L3(E)` of counterfactual queries -/

/-- A type of `L3(E)`: a list of `m` sets of variables `S_1, ..., S_m`. -/
abbrev CFType (V : Type u) : Type u := Σ m : ℕ, Fin m → Set V

/-- The empty list of sets of variables: the type of "no input". -/
def CFType.empty (V : Type u) : CFType V := ⟨0, Fin.elim0⟩

/-- The object of a list `S_1, ..., S_m` in `DStoch`: a setting of each set, `∏_j ⟦S_j⟧`. -/
abbrev cfObj {V : Type u} (Val : V → Type u) (T : CFType V) : DStoch.{u} :=
  DStoch.of (∀ j : Fin T.1, Setting Val (T.2 j))

/-- **The counterfactual queries** of Section 5.4. For each number `m` of worlds and each choice
of sets `S_j, Y_j`, there is one query `Y_1 | S_1, ..., Y_m | S_m` from the list `S` to the list
`Y`. -/
inductive CFQuery {V : Type u} : CFType V → CFType V → Type u
  /-- The query `Y_1 | S_1, ..., Y_m | S_m`. -/
  | mk (m : ℕ) (S Y : Fin m → Set V) : CFQuery ⟨m, S⟩ ⟨m, Y⟩

/-- There is at most one counterfactual query between two lists. -/
instance {V : Type u} (X Y : CFType V) : Subsingleton (CFQuery X Y) :=
  ⟨fun q q' ↦ by cases q; cases q'; rfl⟩

/-- **The signature `L3(E)`** (Section 5.4): lists of sets of variables, and counterfactual
queries between them. -/
def cfSignature (V : Type u) : QuerySignature.{u, u} where
  Ty := CFType V
  Query := CFQuery

/-- **Concrete counterfactual queries, with a chosen input.** The query `Y_1 | S_1, ..., Y_m | S_m`
has no ordinary input (the empty list), the chosen input `S_1, ..., S_m`, and outputs
`Y_1, ..., Y_m`. Filling the chosen input with a sharp state `s` gives the concrete query
`Y_1 | s_1, ..., Y_m | s_m` (Proposition 18). -/
inductive CFParamQuery {V : Type u} : CFType V → CFType V → CFType V → Type u
  /-- The query `Y_1 | S_1, ..., Y_m | S_m`, with chosen input `S`. Its ordinary input is a list
  `E` of length zero; all such lists are equal, and we keep `E` general only so that `π` maps
  queries to queries without a cast. -/
  | mk (m : ℕ) (S Y : Fin m → Set V) (E : Fin 0 → Set V) : CFParamQuery ⟨0, E⟩ ⟨m, S⟩ ⟨m, Y⟩

/-- There is at most one counterfactual query with given inputs, chosen input and outputs. -/
theorem CFParamQuery.eq {V : Type u} {X Z Y : CFType V} (q q' : CFParamQuery X Z Y) : q = q' := by
  cases q; cases q'; rfl

/-- The signature of counterfactual queries with chosen inputs. -/
def cfParamSignature (V : Type u) : ParamQuerySignature.{u, u} where
  Ty := CFType V
  Query := CFParamQuery

/-! ## FCMs answer counterfactual queries -/

namespace FCM

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)] (M : FCM Val)

/-- **Equation (30) as a model of `L3(E)` in `DStoch`.** The query `Y_1 | S_1, ..., Y_m | S_m` is
answered by the channel `cfChannel S Y`: sample the noise once, run every world with its
intervention, and read the outputs. -/
noncomputable def cfModel : QueryModel (cfSignature V) DStoch.{u} where
  obj := cfObj Val
  sem {X Y} q := match X, Y, q with
    | _, _, .mk _ S Y => M.cfChannel S Y

/-- The answer to `Y_1 | S_1, ..., Y_m | S_m` is the counterfactual channel. -/
@[simp] theorem cfModel_sem (m : ℕ) (S Y : Fin m → Set V) :
    M.cfModel.sem (CFQuery.mk m S Y) = M.cfChannel S Y := rfl

/-- The same answers, for queries with a chosen input: the query `Y_1 | S_1, ..., Y_m | S_m`
ignores its (empty) ordinary input and runs the counterfactual channel on its chosen input. -/
noncomputable def cfParamModel : ParamQueryModel (cfParamSignature V) DStoch.{u} where
  obj := cfObj Val
  sem {X Z Y} q := match X, Z, Y, q with
    | _, _, _, .mk _ S Y _ => fun p ↦ M.cfChannel S Y p.2

/-- The answer to `Y_1 | S_1, ..., Y_m | S_m` with chosen input `S`. -/
@[simp] theorem cfParamModel_sem_apply (m : ℕ) (S Y : Fin m → Set V) (E : Fin 0 → Set V)
    (p : (cfObj Val ⟨0, E⟩ ⊗ cfObj Val ⟨m, S⟩ : DStoch)) :
    M.cfParamModel.sem (CFParamQuery.mk m S Y E) p = M.cfChannel S Y p.2 := rfl

end FCM

/-! ## The alignment on counterfactual types -/

section Alignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}

namespace CellAlignment

variable (A : CellAlignment ValL ValH)

/-- `π` on lists of sets: `π(S_1, ..., S_m) = π(S_1), ..., π(S_m)`. -/
def cfTypeMap (T : CFType VH) : CFType VL := ⟨T.1, fun j ↦ A.cellSet (T.2 j)⟩

/-- `τ` in every world is surjective, because each `τ_S` is. -/
theorem tauWorlds_surjective {m : ℕ} (Y : Fin m → Set VH) :
    Function.Surjective (A.tauWorlds Y) := by
  intro t
  choose w hw using fun j ↦ A.tauSet_surjective (Y j) (t j)
  exact ⟨w, funext hw⟩

/-- **The type alignment of Proposition 36.** The list `S_1, ..., S_m` goes to
`π(S_1), ..., π(S_m)`, and `τ` acts in each world. Each `τ` is a function channel, so it is
deterministic, and it is epic because it is surjective. -/
noncomputable def cfTypeAlignment : TypeAlignment (cfObj ValL) (cfObj ValH) where
  typeMap := A.cfTypeMap
  tau T := DStoch.ofFun (A.tauWorlds T.2)
  tau_epi T := (DStoch.epi_ofFun_iff _).2 (A.tauWorlds_surjective T.2)
  tau_deterministic T := DStoch.deterministic_ofFun (A.tauWorlds T.2)

/-- The abstraction map on a list is `τ` in every world, as a function channel. -/
@[simp] theorem cfTypeAlignment_tau (T : CFType VH) :
    A.cfTypeAlignment.tau T = DStoch.ofFun (A.tauWorlds T.2) := rfl

/-- **Equation (32).** The query `Y_1 | S_1, ..., Y_m | S_m` goes down to
`π(Y_1) | π(S_1), ..., π(Y_m) | π(S_m)`. -/
def cfQueryMap : ∀ {X Y : CFType VH}, CFQuery X Y → CFQuery (A.cfTypeMap X) (A.cfTypeMap Y)
  | _, _, .mk m S Y => .mk m (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j))

/-- Equation (32) for queries with a chosen input. -/
def cfParamQueryMap :
    ∀ {X Z Y : CFType VH}, CFParamQuery X Z Y →
      CFParamQuery (A.cfTypeMap X) (A.cfTypeMap Z) (A.cfTypeMap Y)
  | _, _, _, .mk m S Y E =>
    .mk m (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) (fun j ↦ A.cellSet (E j))

/-- With non-empty cells, `π` is injective on sets of variables: `π(S)` determines `S`. -/
theorem cellSet_injective (hne : ∀ X, (A.cellOf X).Nonempty) : Function.Injective A.cellSet := by
  have key : ∀ {S T : Set VH}, A.cellSet S = A.cellSet T → S ⊆ T := by
    intro S T hST X hX
    obtain ⟨y, hy⟩ := hne X
    have : y ∈ A.cellSet T := hST ▸ ⟨X, hX, hy⟩
    obtain ⟨X', hX', hy'⟩ := this
    have : X = X' := Option.some_injective _ ((hy : A.cell y = some X).symm.trans hy')
    exact this ▸ hX'
  exact fun S T h ↦ Set.Subset.antisymm (key h) (key h.symm)

end CellAlignment

/-! ## Proposition 36 -/

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]
  (A : CellAlignment ValL ValH) (L : FCM ValL) (H : FCM ValH)

/-- Consistency (15) for one counterfactual query, in `DStoch`, is Equation (31) at that query:
at every input `s`, the low-level answer pushed through `τ` equals the high-level answer at
`τ(s)`. -/
theorem cfConsistent_iff (m : ℕ) (S Y : Fin m → Set VH) :
    A.cfTypeAlignment.Consistent (L.cfModel.sem (A.cfQueryMap (CFQuery.mk m S Y)))
        (H.cfModel.sem (CFQuery.mk m S Y)) ↔
      ∀ s : ∀ j, Setting ValL (A.cellSet (S j)),
        (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).map (A.tauWorlds Y) =
          H.cfChannel S Y (A.tauWorlds S s) := by
  change (fun s ↦ (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) s).bind
      (fun w ↦ PMF.pure (A.tauWorlds Y w))) =
    (fun s ↦ (PMF.pure (A.tauWorlds S s)).bind (H.cfChannel S Y)) ↔ _
  simp only [PMF.pure_bind]
  exact funext_iff

/-- **Proposition 36, as consistency.** A cell alignment is a counterfactual abstraction
(Definition 35) exactly when every counterfactual query is consistent (Equation (15)) with its
image under Equation (32), in the Markov category `DStoch`. -/
theorem isCounterfactual_iff_consistent :
    IsCounterfactual A L H ↔ ∀ {X Y : CFType VH} (q : CFQuery X Y),
      A.cfTypeAlignment.Consistent (L.cfModel.sem (A.cfQueryMap q)) (H.cfModel.sem q) := by
  constructor
  · intro h X Y q
    cases q with
    | mk m S Y => exact (cfConsistent_iff A L H m S Y).2 (h m S Y)
  · intro h m S Y s
    exact (cfConsistent_iff A L H m S Y).1 (h (CFQuery.mk m S Y)) s

/-- **Proposition 36, forward direction.** A counterfactual abstraction is a downward abstraction
`(L, L3(E_L)) ⇄ (H, L3(E_H))` in `DStoch`, with query map Equation (32). -/
noncomputable def IsCounterfactual.toDownward (h : IsCounterfactual A L H) :
    DownwardAbstraction L.cfModel H.cfModel where
  toTypeAlignment := A.cfTypeAlignment
  queryMap := A.cfQueryMap
  consistent q := (isCounterfactual_iff_consistent A L H).1 h q

/-- **Proposition 36, both directions.** A cell alignment is a counterfactual abstraction exactly
when its type alignment on lists of variables (`π` and `τ` world by world) underlies a downward
abstraction between the counterfactual query models in `DStoch`. The query map is then
Equation (32), because there is only one counterfactual query between two lists
(`CFQuery`'s `Subsingleton` instance). -/
theorem isCounterfactual_iff_downward :
    IsCounterfactual A L H ↔
      ∃ D : DownwardAbstraction L.cfModel H.cfModel, D.toTypeAlignment = A.cfTypeAlignment := by
  constructor
  · intro h
    exact ⟨h.toDownward A L H, rfl⟩
  · rintro ⟨⟨ta, qm, cons⟩, hD⟩
    dsimp only at hD
    subst hD
    refine (isCounterfactual_iff_consistent A L H).2 fun q ↦ ?_
    have hq : qm q = A.cfQueryMap q := Subsingleton.elim (α := CFQuery _ _) _ _
    have := cons q
    rwa [hq] at this

/-! ## Corollary 37 -/

/-- Equation (31) in the form that Proposition 18 needs: a counterfactual query with its chosen
input, consistent with its image under Equation (32). -/
theorem IsCounterfactual.paramConsistent (h : IsCounterfactual A L H) {X Z Y : CFType VH}
    (q : CFParamQuery X Z Y) :
    L.cfParamModel.sem (A.cfParamQueryMap q) ≫ A.cfTypeAlignment.tau Y =
      (A.cfTypeAlignment.tau X ⊗ₘ A.cfTypeAlignment.tau Z) ≫ H.cfParamModel.sem q := by
  cases q with
  | mk m S Y E =>
    ext1 p
    change (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) p.2).bind
        (fun w ↦ PMF.pure (A.tauWorlds Y w)) =
      ((PMF.pure (A.tauWorlds E p.1)).bind fun a ↦ (PMF.pure (A.tauWorlds S p.2)).bind
        fun b ↦ PMF.pure (a, b)).bind (fun r ↦ H.cfChannel S Y r.2)
    simp only [PMF.pure_bind]
    exact h m S Y p.2

/-- A counterfactual abstraction as a downward abstraction between counterfactual queries with
chosen inputs: the input of Proposition 18. -/
noncomputable def IsCounterfactual.toParamDownward (h : IsCounterfactual A L H) :
    ParamDownwardAbstraction L.cfParamModel H.cfParamModel where
  toTypeAlignment := A.cfTypeAlignment
  queryMap := A.cfParamQueryMap
  consistent q := h.paramConsistent A L H q

/-- In `DStoch`, `τ` is surjective on sharp states (the hypothesis of Proposition 18): a sharp
state is an element (`DStoch.sharpStateEquiv`), and `τ` is surjective in every world. -/
theorem IsCounterfactual.surjectiveOnSharp (h : IsCounterfactual A L H) :
    (h.toParamDownward A L H).SurjectiveOnSharp := by
  intro Z sH
  obtain ⟨w, hw⟩ := A.tauWorlds_surjective Z.2 (DStoch.sharpStateEquiv _ sH)
  refine ⟨(DStoch.sharpStateEquiv _).symm w, ?_⟩
  rw [DStoch.sharpState_state_eq _ sH]
  ext1 ⟨⟩
  change (PMF.pure w).bind (fun v ↦ PMF.pure (A.tauWorlds Z.2 v)) =
    PMF.pure (DStoch.sharpStateEquiv _ sH)
  rw [PMF.pure_bind, hw]
  rfl

/-- With non-empty cells, the query map (32) is injective, because `π` is injective on sets of
variables. Proposition 18 needs this (see finding 1 in STATUS.md). -/
theorem IsCounterfactual.queryInjective (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) : (h.toParamDownward A L H).QueryInjective := by
  intro X Y Z Z' q q' hq
  have hZ : A.cfTypeMap Z = A.cfTypeMap Z' := congrArg Sigma.fst hq
  have hZZ : Z = Z' := by
    obtain ⟨m, S⟩ := Z
    obtain ⟨m', S'⟩ := Z'
    obtain ⟨rfl, hS⟩ := Sigma.mk.inj_iff.1 hZ
    have : S = S' := funext fun j ↦ A.cellSet_injective hne (congrFun (eq_of_heq hS) j)
    rw [this]
  subst hZZ
  rw [CFParamQuery.eq (V := VH) q q']

/-- **Corollary 37.** A counterfactual abstraction with non-empty cells gives an upward abstraction
between the concrete counterfactual queries `Y_1 | s_1, ..., Y_m | s_m` of `L` and of `H`, in
`DStoch`. We obtain it from Proposition 18. The paper assumes surjective `τ`, which every cell
alignment has; we also assume non-empty cells, which make Equation (33) a function. -/
noncomputable def IsCounterfactual.toConcreteUpward (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) :
    UpwardAbstraction L.cfParamModel.sharpModel H.cfParamModel.sharpModel :=
  (h.toParamDownward A L H).toUpward (h.surjectiveOnSharp A L H) (h.queryInjective A L H hne)

/-- **Equation (33).** The upward abstraction of Corollary 37 sends the concrete low-level query
`π(Y_1) | s_1, ..., π(Y_m) | s_m` to `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m`. -/
theorem IsCounterfactual.toConcreteUpward_omega (h : IsCounterfactual A L H)
    (hne : ∀ X, (A.cellOf X).Nonempty) {X Y Z : CFType VH} (q : CFParamQuery X Z Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) :
    (h.toConcreteUpward A L H hne).omega (X := X) (Y := Y)
        ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ =
      some ⟨Z, q, (h.toParamDownward A L H).liftSharp s⟩ :=
  (h.toParamDownward A L H).toUpward_omega _ _ q s

/-! ## Corollary 38 -/

/-- `τ` applied to a low-level sharp state: the sharp state `τ ∘ s` of the high-level list. -/
noncomputable def CellAlignment.cfLiftSharp {Z : CFType VH}
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) :
    SharpState (cfObj ValH Z) :=
  haveI := DStoch.deterministic_ofFun (X := cfObj ValL (A.cfTypeMap Z)) (Y := cfObj ValH Z)
    (A.tauWorlds Z.2)
  s.push (DStoch.ofFun (A.tauWorlds Z.2))

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- Lifting the sharp state at `w` gives the sharp state at `τ(w)`. -/
theorem CellAlignment.cfLiftSharp_symm {Z : CFType VH}
    (w : ∀ j : Fin Z.1, Setting ValL (A.cellSet (Z.2 j))) :
    A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w) =
      (DStoch.sharpStateEquiv (cfObj ValH Z)).symm (A.tauWorlds Z.2 w) := by
  apply SharpState.ext
  ext1 ⟨⟩
  change (PMF.pure w).bind (fun v ↦ PMF.pure (A.tauWorlds Z.2 v)) = PMF.pure (A.tauWorlds Z.2 w)
  exact PMF.pure_bind _ _

/-- A concrete high-level counterfactual query `Y_1 | t_1, ..., Y_m | t_m`, read as a
`ConcreteCFQuery`: its worlds, intervened sets, read sets, and values. -/
noncomputable def cfConcrete {X Y : CFType VH}
    (r : (H.cfParamModel.sharpSignature).Query X Y) : ConcreteCFQuery ValH :=
  match X, Y, r with
  | _, _, ⟨_, .mk m S Y _, t⟩ => ⟨m, S, Y, DStoch.sharpStateEquiv _ t⟩

/-- The concrete high-level counterfactual queries that lie in the collection `Q`. -/
noncomputable def cfModelOn (Q : Set (ConcreteCFQuery ValH)) :=
  H.cfParamModel.sharpModel.restrict fun r ↦ cfConcrete H r ∈ Q

open Classical in
/-- **Equation (33), restricted to a collection `Q`.** The concrete low-level query
`π(Y_1) | s_1, ..., π(Y_m) | s_m` goes up to `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m` when the latter
lies in `Q`; otherwise `ω` is undefined. -/
noncomputable def CellAlignment.cfOmegaOn (Q : Set (ConcreteCFQuery ValH)) {X Y : CFType VH}
    (r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) :
    Option ((H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y) :=
  if h : ∃ (Z : CFType VH) (q : CFParamQuery X Z Y) (s : SharpState (cfObj ValL (A.cfTypeMap Z))),
      r = ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ ∧
        cfConcrete H ⟨Z, q, A.cfLiftSharp s⟩ ∈ Q then
    some ⟨⟨h.choose, h.choose_spec.choose, A.cfLiftSharp h.choose_spec.choose_spec.choose⟩,
      h.choose_spec.choose_spec.choose_spec.2⟩
  else none

omit [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] in
/-- With non-empty cells, `π` is injective on lists of sets of variables. -/
theorem CellAlignment.cfTypeMap_injective (hne : ∀ X, (A.cellOf X).Nonempty) :
    Function.Injective A.cfTypeMap := by
  rintro ⟨m, S⟩ ⟨m', S'⟩ hZ
  obtain ⟨rfl, hS⟩ := Sigma.mk.inj_iff.1 hZ
  have : S = S' := funext fun j ↦ A.cellSet_injective hne (congrFun (eq_of_heq hS) j)
  rw [this]

/-- With non-empty cells, a concrete low-level query of the form `(π q, s)` determines `q` and
`s`. -/
theorem CellAlignment.cfSharp_inj (hne : ∀ X, (A.cellOf X).Nonempty) {X Y Z Z' : CFType VH}
    (q : CFParamQuery X Z Y) (q' : CFParamQuery X Z' Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z))) (s' : SharpState (cfObj ValL (A.cfTypeMap Z')))
    (h : (⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ :
      (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) =
        ⟨A.cfTypeMap Z', A.cfParamQueryMap q', s'⟩) :
    (⟨Z, q, A.cfLiftSharp s⟩ : (H.cfParamModel.sharpSignature).Query X Y) =
      ⟨Z', q', A.cfLiftSharp s'⟩ := by
  have hZ : Z = Z' := A.cfTypeMap_injective hne (congrArg Sigma.fst h)
  subst hZ
  rw [CFParamQuery.eq (V := VH) q q']
  obtain ⟨-, hrest⟩ := Sigma.mk.inj_iff.1 h
  rw [(Prod.mk.inj (eq_of_heq hrest)).2]

/-- Whenever the restricted `ω` is defined, its input is some `(π q, s)` and its output is
`(q, τ ∘ s)`. -/
theorem CellAlignment.cfOmegaOn_eq_some {Q : Set (ConcreteCFQuery ValH)} {X Y : CFType VH}
    {r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)}
    {rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y}
    (h : A.cfOmegaOn L H Q r = some rH) :
    ∃ (Z : CFType VH) (q : CFParamQuery X Z Y) (s : SharpState (cfObj ValL (A.cfTypeMap Z))),
      r = ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ ∧ rH.val = ⟨Z, q, A.cfLiftSharp s⟩ := by
  unfold CellAlignment.cfOmegaOn at h
  split_ifs at h with hex
  refine ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.1, ?_⟩
  rw [← Option.some_inj.1 h]

/-- With non-empty cells, the restricted `ω` is defined at `(π q, s)` whenever `(q, τ ∘ s)` lies
in `Q`, and its value is `(q, τ ∘ s)`: Equation (33). -/
theorem CellAlignment.cfOmegaOn_apply (hne : ∀ X, (A.cellOf X).Nonempty)
    {Q : Set (ConcreteCFQuery ValH)} {X Y Z : CFType VH} (q : CFParamQuery X Z Y)
    (s : SharpState (cfObj ValL (A.cfTypeMap Z)))
    (hmem : cfConcrete H ⟨Z, q, A.cfLiftSharp s⟩ ∈ Q) :
    A.cfOmegaOn L H Q (X := X) (Y := Y) ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ =
      some ⟨⟨Z, q, A.cfLiftSharp s⟩, hmem⟩ := by
  have hex : ∃ (Z' : CFType VH) (q' : CFParamQuery X Z' Y)
      (s' : SharpState (cfObj ValL (A.cfTypeMap Z'))),
      (⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ :
        (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y)) =
          ⟨A.cfTypeMap Z', A.cfParamQueryMap q', s'⟩ ∧
        cfConcrete H ⟨Z', q', A.cfLiftSharp s'⟩ ∈ Q := ⟨Z, q, s, rfl, hmem⟩
  obtain ⟨r, hr⟩ : ∃ r, A.cfOmegaOn L H Q (X := X) (Y := Y)
      ⟨A.cfTypeMap Z, A.cfParamQueryMap q, s⟩ = some r := by
    unfold CellAlignment.cfOmegaOn
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd hex h
  obtain ⟨Z', q', s', hp, hrH⟩ := A.cfOmegaOn_eq_some L H hr
  rw [hr]
  congr 1
  apply Subtype.ext
  rw [hrH]
  exact (A.cfSharp_inj L H hne q q' s s' hp).symm

/-- Consistency of a concrete counterfactual query `(π q, s)` with `(q, τ ∘ s)`, in `DStoch`, is
Equation (34) at the element `w` of the sharp state `s`. -/
theorem cfSharpConsistent_iff (m : ℕ) (S Y : Fin m → Set VH) (E : Fin 0 → Set VH)
    (w : ∀ j : Fin m, Setting ValL (A.cellSet (S j))) :
    A.cfTypeAlignment.Consistent
        (L.cfParamModel.sharpModel.sem (X := A.cfTypeMap ⟨0, E⟩) (Y := A.cfTypeMap ⟨m, Y⟩)
          ⟨A.cfTypeMap ⟨m, S⟩, A.cfParamQueryMap (CFParamQuery.mk m S Y E),
            (DStoch.sharpStateEquiv _).symm w⟩)
        (H.cfParamModel.sharpModel.sem
          ⟨⟨m, S⟩, CFParamQuery.mk m S Y E, A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w)⟩) ↔
      (L.cfChannel (fun j ↦ A.cellSet (S j)) (fun j ↦ A.cellSet (Y j)) w).map (A.tauWorlds Y) =
        H.cfChannel S Y (A.tauWorlds S w) := by
  rw [A.cfLiftSharp_symm]
  unfold TypeAlignment.Consistent
  change (fun x ↦ ((PMF.pure (x, PUnit.unit)).bind (fun y ↦ ((PMF.pure w).bind
      (fun b ↦ PMF.pure (y.1, b))).bind (fun r ↦ L.cfChannel (fun j ↦ A.cellSet (S j))
        (fun j ↦ A.cellSet (Y j)) r.2))).bind (fun v ↦ PMF.pure (A.tauWorlds Y v))) =
    (fun x ↦ (PMF.pure (A.tauWorlds E x)).bind (fun y ↦ (PMF.pure (y, PUnit.unit)).bind
      (fun z ↦ ((PMF.pure (A.tauWorlds S w)).bind (fun b ↦ PMF.pure (z.1, b))).bind
        (fun r ↦ H.cfChannel S Y r.2)))) ↔ _
  simp only [PMF.pure_bind]
  constructor
  · intro h
    exact congrFun h fun j ↦ j.elim0
  · intro h
    funext x
    exact h

omit [∀ X, Nonempty (ValL X)] in
/-- The concrete high-level query `Y_1 | τ ∘ s_1, ..., Y_m | τ ∘ s_m`, read as a `ConcreteCFQuery`,
has the values `τ(w)`, where `w` is the element of the sharp state `s`. -/
theorem cfConcrete_lift (m : ℕ) (S Y : Fin m → Set VH) (E : Fin 0 → Set VH)
    (w : ∀ j : Fin m, Setting ValL (A.cellSet (S j))) :
    cfConcrete H (⟨⟨m, S⟩, CFParamQuery.mk m S Y E,
      A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm w)⟩ :
        (H.cfParamModel.sharpSignature).Query ⟨0, E⟩ ⟨m, Y⟩) =
      ⟨m, S, Y, A.tauWorlds S w⟩ := by
  change (⟨m, S, Y, DStoch.sharpStateEquiv _
    (A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm w))⟩ :
      ConcreteCFQuery ValH) = _
  rw [A.cfLiftSharp_symm, Equiv.apply_symm_apply]

/-- **The data of Corollary 38 determines an upward abstraction.** The type alignment of
Proposition 36 and the restricted map `ω` of Equation (33) satisfy the two conditions of
Definition 16 towards the queries in `Q`: `ω` is surjective, and consistent where defined. -/
structure DeterminesUpwardOn (Q : Set (ConcreteCFQuery ValH)) : Prop where
  /-- Every concrete high-level query in `Q` is reached by `ω`. -/
  surjective : ∀ {X Y : CFType VH}
    (rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y),
    ∃ r, A.cfOmegaOn L H Q r = some rH
  /-- Each pair `(r, ω r)` is consistent (Equation (34)). -/
  consistent : ∀ {X Y : CFType VH}
    (r : (L.cfParamModel.sharpSignature).Query (A.cfTypeMap X) (A.cfTypeMap Y))
    (rH : (H.cfParamModel.sharpSignature.restrict fun r ↦ cfConcrete H r ∈ Q).Query X Y),
    A.cfOmegaOn L H Q r = some rH →
      A.cfTypeAlignment.Consistent (L.cfParamModel.sharpModel.sem r) ((cfModelOn H Q).sem rH)

/-- The upward abstraction `(L, L3(E_L)) ⇄ (H, Q)` that the data determines, with `ω` given by
Equation (33). -/
noncomputable def DeterminesUpwardOn.toUpward {Q : Set (ConcreteCFQuery ValH)}
    (h : DeterminesUpwardOn A L H Q) :
    UpwardAbstraction L.cfParamModel.sharpModel (cfModelOn H Q) where
  toTypeAlignment := A.cfTypeAlignment
  omega := A.cfOmegaOn L H Q
  omega_surjective := h.surjective
  consistent := h.consistent

/-- **Corollary 38.** Assume every cell is non-empty. The FCMs `L` and `H` are Q-τ consistent for
a collection `Q` of concrete high-level counterfactual queries exactly when the data `(π, τ)`,
with `ω` given by Equation (33), determines an upward abstraction `(L, L3(E_L)) ⇄ (H, Q)`.
Non-empty cells go beyond the paper: they make Equation (33) a function. -/
theorem qTauConsistent_iff_determinesUpwardOn (hne : ∀ X, (A.cellOf X).Nonempty)
    (Q : Set (ConcreteCFQuery ValH)) :
    QTauConsistent A L H Q ↔ DeterminesUpwardOn A L H Q := by
  constructor
  · intro hQ
    refine ⟨fun {X Y} rH ↦ ?_, fun {X Y} r rH hr ↦ ?_⟩
    · obtain ⟨⟨Z, q, t⟩, hmem⟩ := rH
      obtain ⟨w, hw⟩ := A.tauWorlds_surjective Z.2 (DStoch.sharpStateEquiv _ t)
      have hlift : A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w) = t := by
        exact (A.cfLiftSharp_symm w).trans ((congrArg _ hw).trans (Equiv.symm_apply_apply _ t))
      refine ⟨⟨A.cfTypeMap Z, A.cfParamQueryMap q, (DStoch.sharpStateEquiv _).symm w⟩, ?_⟩
      have hmem' : cfConcrete H ⟨Z, q, A.cfLiftSharp ((DStoch.sharpStateEquiv _).symm w)⟩ ∈ Q := by
        rw [hlift]; exact hmem
      refine (A.cfOmegaOn_apply L H hne q _ hmem').trans (congrArg some (Subtype.ext ?_))
      simp only [hlift]
      rfl
    · obtain ⟨Z, q, s, rfl, hrH⟩ := A.cfOmegaOn_eq_some L H hr
      obtain ⟨rH, hmem⟩ := rH
      dsimp only at hrH
      subst hrH
      obtain ⟨w, rfl⟩ := (DStoch.sharpStateEquiv _).symm.surjective s
      cases q with
      | mk m S Y E =>
        refine (cfSharpConsistent_iff A L H m S Y E w).2 ?_
        have hmem' : (⟨m, S, Y, A.tauWorlds S w⟩ : ConcreteCFQuery ValH) ∈ Q :=
          cast (congrArg (· ∈ Q) (cfConcrete_lift A H m S Y E w)) hmem
        exact hQ _ hmem' w rfl
  · intro hD q hq s hs
    obtain ⟨m, S, Y, t⟩ := q
    dsimp only at hs ⊢
    have hq' : (⟨m, S, Y, A.tauWorlds S s⟩ : ConcreteCFQuery ValH) ∈ Q := by
      have : (⟨m, S, Y, A.tauWorlds S s⟩ : ConcreteCFQuery ValH) = ⟨m, S, Y, t⟩ :=
        congrArg _ hs
      rw [this]
      exact hq
    have hmem : cfConcrete H (⟨⟨m, S⟩, CFParamQuery.mk m S Y Fin.elim0,
        A.cfLiftSharp ((DStoch.sharpStateEquiv (cfObj ValL (A.cfTypeMap ⟨m, S⟩))).symm s)⟩ :
          (H.cfParamModel.sharpSignature).Query ⟨0, Fin.elim0⟩ ⟨m, Y⟩) ∈ Q :=
      cast (congrArg (· ∈ Q) (cfConcrete_lift A H m S Y Fin.elim0 s)).symm hq'
    have hc := hD.consistent _ _
      (A.cfOmegaOn_apply L H hne (CFParamQuery.mk m S Y Fin.elim0) _ hmem)
    rw [← hs]
    exact (cfSharpConsistent_iff A L H m S Y Fin.elim0 s).1 hc

end Alignment

end CompositionalAbstraction.Causal
