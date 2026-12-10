import LeanInterp.CompositionalAbstraction.Abstraction
import LeanInterp.CausalAbstraction.Interchange

/-!
# Deterministic open causal models and their queries (Lorenz and Tull, Sections 3.1 and 3.2)

The paper's causal models are causal Bayesian networks with **inputs**: variables with no
mechanism, whose values are supplied from outside (Definition 10). Its queries ask for the
output values given the inputs, possibly after an intervention.

This file treats the **deterministic** case, where every mechanism is a function and the
semantics category is `Type` (functions). That is the case that Geiger et al. formalize, so we
build directly on their causal models (`CausalAbstraction.CausalModel`): a family of mechanisms
whose solutions are the settings that every mechanism leaves unchanged.

* An `OpenModel` is a Geiger causal model with a set of input variables, a set of output
  variables, and a well-founded evaluation order (`IsRecursive`), the Lean form of the paper's
  acyclicity. Each hard intervention then has exactly one solution.
* `Setting Val S` is a setting of the variables in `S`: the object `⟦S⟧ = ∏_{X ∈ S} ⟦X⟧`.
* `OpenModel.run M x` is the unique solution of `M` under the hard intervention `x`.
* `OpenModel.doChannel M A B O` is the input-output function of the paper's Equation (10): fix the
  variables of `A` and `B` to the given values, solve, and read the variables of `O`. With `A` the
  inputs and `B = S` it is the abstract Do-query `Do(S)`; with `B = ∅` it is the input-output
  query `(O | V_in)` of Section 3.2.1.

The inputs of an open model are given values by a hard intervention, exactly as Geiger et al.
supply inputs. The mechanisms that Geiger's model gives the input variables are never used by
any query below, which is the meaning of "inputs have no mechanism".

## Main declarations

* `Setting`, `OpenModel`, `OpenModel.fix`, `OpenModel.run`: the objects of Section 3.1.
* `OpenModel.doChannel`, `OpenModel.ioChannel`: Equations (8) and (10).
* `OpenModel.doSignature`, `OpenModel.doModel`: the abstract Do-queries `Do(V)` as a signature
  with chosen inputs, and their model in `Type` (Section 3.2.3).
* `OpenModel.run_eq_of_fix`, `OpenModel.run_mem_solutions`: basic facts about solving.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction

universe u v

variable {V : Type u} {Val : V → Type v}

/-- A **setting of the variables in `S`**: a value for each `X ∈ S`. It is the semantics
`⟦S⟧ = ∏_{X ∈ S} ⟦X⟧` of the list of variables `S` in `Type`. -/
abbrev Setting (Val : V → Type v) (S : Set V) : Type (max u v) := ∀ X : S, Val X

/-- Restrict a total setting to the variables in `S`. -/
def TotalSetting.toSetting (S : Set V) (v : TotalSetting Val) : Setting Val S := fun X ↦ v X

/-- Restrict a setting of `T` to a subset `S ⊆ T`. -/
def Setting.restrict {S T : Set V} (h : S ⊆ T) (t : Setting Val T) : Setting Val S :=
  fun X ↦ t ⟨X, h X.property⟩

/-- Restricting settings to a subset is surjective when every variable has a value: extend a
setting of the subset by arbitrary values. -/
theorem Setting.restrict_surjective [∀ X, Nonempty (Val X)] {S T : Set V} (h : S ⊆ T) :
    Function.Surjective (Setting.restrict (Val := Val) h) := by
  classical
  intro s
  refine ⟨fun X ↦ if hX : X.val ∈ S then s ⟨X, hX⟩ else Classical.arbitrary _, ?_⟩
  funext X
  simp [Setting.restrict, X.property]

/-- A **deterministic open causal model** (Definition 10 in the category of functions). It is a
causal model in the sense of Geiger et al., together with a set of input variables, a set of
output variables, and a well-founded order in which it can be evaluated. -/
structure OpenModel (Val : V → Type v) where
  /-- The mechanisms. -/
  model : CausalModel Val
  /-- The input variables `V_in`. Their values are always supplied by an intervention. -/
  inputs : Set V
  /-- The output variables `V_out`. -/
  outputs : Set V
  /-- The model can be evaluated variable by variable along a well-founded order. This is the
  paper's acyclicity assumption; it gives every hard intervention exactly one solution. -/
  recursive : model.IsRecursive

namespace OpenModel

variable (M : OpenModel Val)

open Classical in
/-- The partial setting that fixes each variable of `A` to its value in `a`, and nothing else. -/
noncomputable def fix (A : Set V) (a : Setting Val A) : PartialSetting Val :=
  fun X ↦ if h : X ∈ A then some (a ⟨X, h⟩) else none

/-- `fix A a` fixes a variable of `A` to its value in `a`. -/
theorem fix_of_mem {A : Set V} (a : Setting Val A) {X : V} (h : X ∈ A) :
    fix A a X = some (a ⟨X, h⟩) := by
  simp [fix, h]

/-- `fix A a` leaves a variable outside `A` unfixed. -/
theorem fix_of_not_mem {A : Set V} (a : Setting Val A) {X : V} (h : X ∉ A) :
    fix A a X = none := by
  simp [fix, h]

/-- Fixing the variables of `A` through a restriction from an equal set `B` is fixing `B`. The
two sets are equal but need not be equal by definition, as for `π(V_H^in)` and `V_L^in`. -/
theorem fix_restrict_of_eq {A B : Set V} (hAB : A = B) (b : Setting Val B) :
    fix A (b.restrict hAB.subset) = fix B b := by
  subst hAB
  rfl

variable [∀ X, Nonempty (Val X)]

/-- **Running the model** under a hard intervention `x`: its unique solution `Solve(M_x)`. -/
noncomputable def run (x : PartialSetting Val) : TotalSetting Val :=
  (M.model.intervene (hard x)).solve

/-- Every hard intervention on an open model has exactly one solution. -/
theorem existsUnique_solution (x : PartialSetting Val) :
    ∃! v, v ∈ (M.model.intervene (hard x)).solutions :=
  (M.recursive.hard x).existsUnique_solution

/-- The run is a solution of the intervened model. -/
theorem run_mem_solutions (x : PartialSetting Val) :
    M.run x ∈ (M.model.intervene (hard x)).solutions :=
  (M.model.intervene (hard x)).solve_mem (M.existsUnique_solution x).exists

/-- The run is the only solution of the intervened model. -/
theorem run_eq_of_mem {x : PartialSetting Val} {v : TotalSetting Val}
    (h : v ∈ (M.model.intervene (hard x)).solutions) : M.run x = v :=
  (M.model.intervene (hard x)).solve_eq (M.existsUnique_solution x) h

/-- A variable fixed by the intervention takes its fixed value in the run. -/
theorem run_eq_of_fix {x : PartialSetting Val} {X : V} {a : Val X} (h : x X = some a) :
    M.run x X = a :=
  ((mem_solutions_hard M.model x _).1 (M.run_mem_solutions x)).1 X a h

/-- A variable not fixed by the intervention satisfies its own mechanism in the run. -/
theorem run_eq_mech {x : PartialSetting Val} {X : V} (h : x X = none) :
    M.run x X = M.model.mech X (M.run x) :=
  ((mem_solutions_hard M.model x _).1 (M.run_mem_solutions x)).2 X h

/-- **The open channel** `M⃗_{Do(B)}` with outputs `O` (Equation (10)). Fix the variables of `A`
to `a` and then those of `B` to `b` (the later assignment wins where they overlap), solve, and
read off `O`. With `A = V_in` this is `P(O | V_in, Do(B))` of Equation (11). -/
noncomputable def doChannel (A B O : Set V) (p : Setting Val A × Setting Val B) : Setting Val O :=
  fun X ↦ M.run (fix A p.1 * fix B p.2) X

/-- **The input-output channel** `M⃗` with outputs `O` (Equation (8)): fix the variables of `A`
(normally the inputs), solve, and read off `O`. -/
noncomputable def ioChannel (A O : Set V) (a : Setting Val A) : Setting Val O :=
  fun X ↦ M.run (fix A a) X

/-- An open channel at a smaller set of outputs is the restriction of the channel at a larger
one: the paper's marginalization, which is immediate for deterministic channels. -/
theorem doChannel_restrict {A B O O' : Set V} (h : O ⊆ O') (p : Setting Val A × Setting Val B) :
    M.doChannel A B O p = (M.doChannel A B O' p).restrict h := rfl

/-! ## The abstract Do-queries as a signature (Section 3.2.3) -/

/-- The **abstract Do-queries** `Do(V)` (Section 3.2.3), as a signature with chosen inputs. Types
are sets of variables. There is a query `Do(S) : V_in ⊗ S → O` exactly when the ordinary inputs
are the model's inputs, the chosen input `S` consists of non-input variables, and `O` consists of
outputs. Such a query is unique, so its type is a proposition. -/
abbrev doSignature : ParamQuerySignature where
  Ty := Set V
  Query X Z Y := PLift (X = M.inputs ∧ Z ⊆ M.inputsᶜ ∧ Y ⊆ M.outputs)

end OpenModel

section DoModel

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)] (M : OpenModel Val)

/-- **The model of abstract Do-queries** in the category of functions (Section 3.2.3, Equation
(10)). A set `S` of variables is answered by its settings `⟦S⟧`, and the query `Do(S)` with
outputs `O` by the open channel `M⃗_{Do(S)} : ⟦V_in⟧ × ⟦S⟧ → ⟦O⟧`. -/
noncomputable def OpenModel.doModel : ParamQueryModel M.doSignature (Type u) where
  obj S := Setting Val S
  sem {X Z Y} _ := TypeCat.ofHom (M.doChannel X Z Y)

end DoModel

end CompositionalAbstraction.Causal
