import LeanInterp.NonLinearRepresentation.Theorem1
import LeanInterp.CausalAbstraction.Interchange

/-!
# Bridge: Sutter et al.'s algorithms as Geiger et al.'s causal models

Sutter, Minder, Hofmann and Pimentel (NeurIPS 2025) describe an algorithm as a DAG with input,
inner and output nodes (`NonLinearRepresentation.Algorithm`). Geiger et al. (*Causal Abstraction*,
arXiv:2301.04709) describe a causal model as a family of mechanisms on all variables
(`CausalAbstraction.CausalModel`). This file relates the two.

* **Models.** Every algorithm is a recursive causal model on the variables `input`, `node η` and
  `output` (`toCausalModel`, `isRecursive`). The input variable has a constant default mechanism.
  Setting the input to `x` and applying an algorithm intervention `J` gives exactly the algorithm's
  run on `x` under `J` (`solve_eq_state`).
* **Interventions.** Every input-restricted intervention of Sutter et al. (Section 3.2) is a
  recursive interchange intervention of Geiger et al. (Definition 45), with input settings as
  sources (`isRecursiveInterchange_of_inputRestricted`). Sutter et al. index interventions by how
  deeply they nest; Geiger et al. index them in the same way.
* **Theorem 1 in Geiger's terms.** Under the hypotheses of `theorem1`, there is a distributed
  abstraction map `τ` such that every input-restricted intervention of the algorithm is realised on
  the network: on every input, reading the intervened network through `τ` gives Geiger's solution
  of the intervened causal model (`theorem1_geiger`).

## Main declarations

* `GVar`, `GVal`, `toCausalModel`, `isRecursive`, `solve_eq_state`.
* `inputSetting`, `ofAlg`, `isRecursiveInterchange_of_inputRestricted`,
  `exists_recursiveInterchange_ne_ofAlg`.
* `theorem1_geiger`.

The converse of the interventions row fails: a recursive interchange intervention may fix the
input variable, which an algorithm intervention never does
(`exists_recursiveInterchange_ne_ofAlg`).
-/

namespace Bridges.NonLinearGeiger

open NonLinearRepresentation CausalAbstraction

variable {X Y Node : Type} {Val : Node → Type}

/-- The variables of the causal model of an algorithm: the input, the inner nodes and the output. -/
inductive GVar (Node : Type) where
  /-- The input variable `η_x`. -/
  | input
  /-- The inner node `η`. -/
  | node (η : Node)
  /-- The output variable `η_y`. -/
  | output

/-- The values of each variable: inputs, node values, and classes. -/
abbrev GVal (X Y : Type) (Val : Node → Type) : GVar Node → Type
  | .input => X
  | .node η => Val η
  | .output => Y

/-- **The algorithm as a causal model** (Geiger et al., Definition 5). The input has the constant
mechanism `x₀`, each inner node applies its mechanism to the input and the earlier nodes, and the
output applies the output map. -/
def toCausalModel (A : Algorithm X Y Node Val) (x₀ : X) : CausalModel (GVal X Y Val) where
  mech
    | .input => fun _ ↦ x₀
    | .node η => fun v ↦ A.mech η (v .input) fun η' _ ↦ v (.node η')
    | .output => fun v ↦ A.out (v .input) fun η ↦ v (.node η)

/-- The order in which the causal model computes its variables: the input first, then the nodes in
the order of the algorithm, then the output. -/
def before (A : Algorithm X Y Node Val) : GVar Node → GVar Node → Prop
  | .input, .node _ => True
  | .input, .output => True
  | .node η', .node η => A.prec η' η
  | .node _, .output => True
  | _, _ => False

/-- The order `before` is well-founded. -/
theorem before_wf (A : Algorithm X Y Node Val) : WellFounded (before A) := by
  have hin : Acc (before A) .input := ⟨_, fun a h ↦ by cases a <;> cases h⟩
  have hnode : ∀ η, Acc (before A) (.node η) := fun η ↦ by
    induction η using A.wf.induction with
    | _ η ih =>
      refine ⟨_, fun a h ↦ ?_⟩
      cases a with
      | input => exact hin
      | node η' => exact ih η' h
      | output => cases h
  refine ⟨fun a ↦ ?_⟩
  cases a with
  | input => exact hin
  | node η => exact hnode η
  | output =>
    refine ⟨_, fun a h ↦ ?_⟩
    cases a with
    | input => exact hin
    | node η => exact hnode η
    | output => cases h

/-- **The causal model of an algorithm is recursive**: each mechanism reads only earlier
variables. -/
theorem isRecursive (A : Algorithm X Y Node Val) (x₀ : X) : (toCausalModel A x₀).IsRecursive := by
  refine ⟨before A, before_wf A, fun a v w h ↦ ?_⟩
  cases a with
  | input => rfl
  | node η =>
    change A.mech η (v .input) (fun η' _ ↦ v (.node η')) =
      A.mech η (w .input) fun η' _ ↦ w (.node η')
    have hfun : (fun η' (_ : A.prec η' η) ↦ v (.node η')) = fun η' _ ↦ w (.node η') := by
      funext η' hη'
      exact h (.node η') hη'
    rw [h .input trivial, hfun]
  | output =>
    change A.out (v .input) (fun η ↦ v (.node η)) = A.out (w .input) fun η ↦ w (.node η)
    have hfun : (fun η ↦ v (.node η)) = fun η ↦ w (.node η) := funext fun η ↦ h (.node η) trivial
    rw [h .input trivial, hfun]

/-- The partial setting that fixes the input to `x` and nothing else. -/
def inputSetting (x : X) : PartialSetting (GVal X Y Val)
  | .input => some x
  | _ => none

/-- An algorithm intervention as a partial setting: it fixes the nodes and the output that `J`
fixes, and leaves the input free. -/
def ofAlg (J : AlgIntervention Y Val) : PartialSetting (GVal X Y Val)
  | .input => none
  | .node η => J (some η)
  | .output => J none

/-- The run of the algorithm on input `x` under `J`, as a total setting. -/
noncomputable def stateSetting (A : Algorithm X Y Node Val) (x : X) (J : AlgIntervention Y Val) :
    TotalSetting (GVal X Y Val)
  | .input => x
  | .node η => A.runNodes x J η
  | .output => A.state x J none

variable [Nonempty X] [Nonempty Y] [∀ η, Nonempty (Val η)]

/-- Every variable of the causal model has a value, so Geiger's settings exist. -/
instance (a : GVar Node) : Nonempty (GVal X Y Val a) := by
  cases a <;> infer_instance

/-- **Geiger's solution is Sutter's run.** Fixing the input to `x` and applying the algorithm
intervention `J` gives the causal model one solution: the run of the algorithm on `x` under `J`. -/
theorem solve_eq_state (A : Algorithm X Y Node Val) (x₀ x : X) (J : AlgIntervention Y Val) :
    ((toCausalModel A x₀).intervene (hard (inputSetting x * ofAlg J))).solve =
      stateSetting A x J := by
  apply CausalModel.solve_eq _ ((isRecursive A x₀).hard _).existsUnique_solution
  intro a
  simp only [CausalModel.intervene_mech]
  cases a with
  | input =>
    rw [hard_apply_of_some (X := GVar.input) (x := x) rfl]
    rfl
  | node η =>
    have hmul :
        (inputSetting x * ofAlg J : PartialSetting (GVal X Y Val)) (.node η) = J (some η) := by
      rw [PartialSetting.mul_apply]
      change (J (some η)).or none = _
      cases J (some η) <;> rfl
    cases hJ : J (some η) with
    | none =>
      rw [hard_apply_of_none (X := GVar.node η) (hmul.trans hJ)]
      exact A.runNodes_of_none hJ
    | some c =>
      rw [hard_apply_of_some (X := GVar.node η) (x := c) (hmul.trans hJ)]
      exact A.runNodes_of_some hJ
  | output =>
    have hmul : (inputSetting x * ofAlg J : PartialSetting (GVal X Y Val)) .output = J none := by
      rw [PartialSetting.mul_apply]
      change (J none).or none = _
      cases J none <;> rfl
    change (J none).getD _ = _
    cases hJ : J none with
    | none =>
      rw [hard_apply_of_none (X := GVar.output) (hmul.trans hJ)]
      rfl
    | some c =>
      rw [hard_apply_of_some (X := GVar.output) (x := c) (hmul.trans hJ)]
      rfl

omit [Nonempty X] [Nonempty Y] [∀ η, Nonempty (Val η)] in
/-- The empty algorithm intervention is the empty partial setting. -/
theorem ofAlg_none : ofAlg (X := X) (AlgIntervention.none (Y := Y) (Val := Val)) = 1 := by
  funext a
  cases a <;> rfl

/-- **Input-restricted interventions are recursive interchange interventions.** Every
input-restricted intervention of nesting depth `n` (Sutter et al., Section 3.2) is a recursive
interchange intervention of depth `n` (Geiger et al., Definition 45) whose sources fix only the
input. -/
theorem isRecursiveInterchange_of_mem_depth [Finite Node] (A : Algorithm X Y Node Val) (x₀ : X) :
    ∀ n, ∀ J ∈ InputRestricted.depth A.state n,
      IsRecursiveInterchange (toCausalModel A x₀) n (ofAlg J) := by
  classical
  intro n
  induction n with
  | zero =>
    intro J hJ
    obtain rfl : J = AlgIntervention.none := hJ
    have h := IsRecursiveInterchange.base (M := toCausalModel A x₀) (k := 0) Fin.elim0
      fun _ ↦ none
    have hone : interchangeIntervention (toCausalModel A x₀) Fin.elim0 (fun _ ↦ none) = 1 := by
      funext a
      rfl
    rwa [hone, ← ofAlg_none] at h
  | succ n ih =>
    intro J hJ
    -- one source per site of the algorithm: the input and inner run it was copied from
    have hsrc : ∀ o, ∃ p : X × AlgIntervention Y Val, p.2 ∈ InputRestricted.depth A.state n ∧
        ∀ c, J o = some c → A.state p.1 p.2 o = c := by
      intro o
      cases hJo : J o with
      | none =>
        refine ⟨(x₀, AlgIntervention.none),
          InputRestricted.depth_mono (Nat.zero_le n) rfl, fun c hc ↦ by cases hc⟩
      | some c =>
        obtain ⟨x', I', hI', hrun⟩ := hJ o c hJo
        exact ⟨(x', I'), hI', fun c' hc' ↦ by cases hc'; exact hrun⟩
    choose p hpdepth hprun using hsrc
    -- index the sites by `Fin k`
    have : Finite (Option Node) := inferInstance
    let e := Finite.equivFin (Option Node)
    let site : GVar Node → Option (Option Node)
      | .input => none
      | .node η => some (some η)
      | .output => some none
    let sources : Fin (Nat.card (Option Node)) → PartialSetting (GVal X Y Val) :=
      fun j ↦ inputSetting (p (e.symm j)).1
    let inner : Fin (Nat.card (Option Node)) → PartialSetting (GVal X Y Val) :=
      fun j ↦ ofAlg (p (e.symm j)).2
    let targets : GVar Node → Option (Fin (Nat.card (Option Node))) := fun a ↦
      match site a with
      | none => none
      | some o => if (J o).isSome then some (e o) else none
    have h := IsRecursiveInterchange.step sources targets inner
      fun j ↦ ih _ (hpdepth (e.symm j))
    convert h using 1
    funext a
    simp only [recursiveInterchange, sources, inner]
    cases a with
    | input => rfl
    | node η =>
      simp only [targets, site]
      change J (some η) = _
      cases hJo : J (some η) with
      | none => rfl
      | some c =>
        simp only [Option.isSome_some, ite_true, Option.map_some, Equiv.symm_apply_apply]
        rw [solve_eq_state]
        exact congrArg some (hprun (some η) c hJo).symm
    | output =>
      simp only [targets, site]
      change J none = _
      cases hJo : J none with
      | none => rfl
      | some c =>
        simp only [Option.isSome_some, ite_true, Option.map_some, Equiv.symm_apply_apply]
        rw [solve_eq_state]
        exact congrArg some (hprun none c hJo).symm

/-- **Input-restricted interventions are recursive interchange interventions** (any depth). -/
theorem isRecursiveInterchange_of_inputRestricted [Finite Node] (A : Algorithm X Y Node Val)
    (x₀ : X) {J : AlgIntervention Y Val} (hJ : InputRestricted A.state J) :
    ∃ n, IsRecursiveInterchange (toCausalModel A x₀) n (ofAlg J) := by
  obtain ⟨n, hn⟩ := InputRestricted.exists_depth hJ
  exact ⟨n, isRecursiveInterchange_of_mem_depth A x₀ n J hn⟩

/-- **The converse fails.** The interchange intervention that copies the input variable from a
source is a recursive interchange intervention of depth `0`, and it is no algorithm intervention:
it fixes the input. -/
theorem exists_recursiveInterchange_ne_ofAlg (A : Algorithm X Y Node Val) (x₀ : X) :
    ∃ i, IsRecursiveInterchange (toCausalModel A x₀) 0 i ∧
      ∀ J : AlgIntervention Y Val, i ≠ ofAlg J := by
  let targets : GVar Node → Option (Fin 1)
    | .input => some 0
    | _ => none
  refine ⟨_, IsRecursiveInterchange.base (fun _ ↦ inputSetting x₀) targets, fun J h ↦ ?_⟩
  have := congrFun h .input
  simp [interchangeIntervention, targets, ofAlg] at this

/-- **Theorem 1 in Geiger's terms.** Under the hypotheses of `theorem1`, some distributed
abstraction map `τ` realises every input-restricted algorithm intervention `J` (equivalently, by
`isRecursiveInterchange_of_inputRestricted`, a recursive interchange intervention with input
sources) by a network intervention `I`. On every input `x`, reading the network under `I` through
`τ` gives the solution of the algorithm's causal model with the input set to `x` and `J`
applied. -/
theorem theorem1_geiger [Countable X] [Finite Y] {A : Algorithm X Y Node Val} {N : Network X Y}
    {argmax : (Y → ℝ) → Y} {T : X → Y} (hArg : IsArgmax argmax) (hInj : InputInjective N)
    (hSurj : StrictOutputSurjective N) (M : MatchableOrdering A N) (hT : SolvesTask N argmax T)
    (hA : A.Computes T) (hCont : LayersContinuous N) (hV : ValueBound Val) (x₀ : X) :
    ∃ τ : DistributedMap N Val, ∀ J, InputRestricted A.state J →
      ∃ I ∈ τ.netInputRestricted, ∀ x, ∀ a : GVar Node,
        (match a with
          | .input => x
          | .node η => τ.tau argmax (τ.netRun I x) (some η)
          | .output => τ.tau argmax (τ.netRun I x) none : GVal X Y Val a) =
        ((toCausalModel A x₀).intervene (hard (inputSetting x * ofAlg J))).solve a := by
  obtain ⟨τ, h⟩ := theorem1 hArg hInj hSurj M hT hA hCont hV
  refine ⟨τ, fun J hJ ↦ ?_⟩
  obtain ⟨I, hI, hrel⟩ := h.onto J hJ
  refine ⟨I, hI, fun x a ↦ ?_⟩
  have hcorr := h.correspond x I hI J hrel
  rw [solve_eq_state]
  cases a with
  | input => rfl
  | node η => exact congrFun hcorr (some η)
  | output => exact congrFun hcorr none

end Bridges.NonLinearGeiger
