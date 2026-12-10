import LeanInterp.CompositionalAbstraction.Causal.Counterfactual
import LeanInterp.CompositionalAbstraction.Semantics.FStoch

/-!
# The signature of counterfactual queries (Lorenz and Tull, arXiv:2602.16612, Section 5.4)

`Counterfactual.lean` states counterfactual abstraction (Definition 35) pointwise, with `PMF`.
This file and its siblings read the same data in the Markov category `DStoch` of discrete
stochastic maps (`Semantics/FStoch.lean`), where the paper's statements live.

* The signature `L3(E)` of **counterfactual queries** has as types the lists of sets of variables.
  A query `Y_1 | S_1, ..., Y_m | S_m` has inputs `S_1, ..., S_m` and outputs `Y_1, ..., Y_m`.
  An FCM answers it by the channel `cfChannel` of Equation (30) (`FCM.cfModel`).
* A cell alignment gives a type alignment on lists of sets (`CellAlignment.cfTypeAlignment`) and
  the query map of Equation (32) (`CellAlignment.cfQueryMap`).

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

end Alignment

end CompositionalAbstraction.Causal
