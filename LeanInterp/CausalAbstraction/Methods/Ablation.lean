import LeanInterp.CausalAbstraction.Interchange

/-!
# Ablation as abstraction by a three-variable collider (Geiger et al., Section 3.5)

An **ablation** replaces some hidden activations of a network `L`, for example by zeros, by mean
values or by values from another input, and asks how behavior changes. The paper reads every
ablation study as an abstraction of `L` by a small high-level model, the **collider**:
* an input `X` with the inputs of `L` as values,
* a bit `Z` that records whether the ablation happened,
* an output `Y` whose mechanism `F_Y(x, z)` copies `L` when `z = 0` and gives the behavior
  expected after ablation when `z = 1`.

The map `τ` reads the input and the output off a low-level setting and sets `Z = 1` exactly when
the ablated component differs from its value on the unablated run. The map `ω` sends inputs to
inputs and the ablation to `Z := 1`.

We prove what this abstraction says, for every choice of `F_Y`.
* On plain inputs, Equation (3) always holds (`collider_correspond_input`).
* On an ablated input, Equation (3) holds **exactly when** the ablation changes the component
  and the ablated output equals `F_Y(x, 1)` (`collider_correspond_ablated_iff`).

The first condition is implicit in the paper: if an ablation happens to leave the component
unchanged on some input, `τ` reads `Z = 0` and the abstraction fails even when the output is the
expected one.

Concept erasure (Section 3.5.1, `erasureMechanism`) and sub-circuit analysis (Section 3.5.2,
`subcircuitMechanism`, `severConnections`) are the two instances that the paper discusses.
-/

namespace CausalAbstraction

universe u v w

/-! ## Common ablations as interventions -/

section Interventions

variable {V : Type u} {Val : V → Type v}

open Classical in
/-- **Constant ablation**: fix every variable in `S` to its value in `g`. Zero ablation takes
`g = 0` and mean ablation takes `g` to be the mean activation. Resample ablation is activation
patching. -/
noncomputable def constantAblation (S : Set V) (g : TotalSetting Val) : PartialSetting Val :=
  fun X ↦ if X ∈ S then some (g X) else none

open Classical in
/-- **Severing connections** (Section 3.5.2): every severed edge `G → H` is cut, so the mechanism
of `H` reads the ablation value `g G` instead of the actual value of `G`. The paper writes this
interventional as `I⟨F_H⟩ = v ↦ F_H(Proj_{G : (G, H) ∉ C̄}(v) ∪ ⋃_{G : (G, H) ∈ C̄} Proj_G(g))`. -/
noncomputable def severConnections (severed : V → V → Prop) (g : TotalSetting Val) :
    Interventional Val :=
  ⟨fun F H v ↦ F H fun G ↦ if severed G H then g G else v G⟩

/-- Severing no connection changes nothing. -/
theorem severConnections_none (g : TotalSetting Val) :
    severConnections (fun _ _ ↦ False) g = 1 := by
  ext F X v
  simp [severConnections]

/-- Severing every connection into `H` makes the mechanism of `H` the constant `F_H(g)`. -/
theorem severConnections_all_into (S : Set V) (g : TotalSetting Val) (M : CausalModel Val)
    {H : V} (hH : H ∈ S) (v : TotalSetting Val) :
    (M.intervene (severConnections (fun _ H ↦ H ∈ S) g)).mech H v = M.mech H g := by
  simp [severConnections, hH]

end Interventions

/-! ## The collider -/

/-- The three variables of the high-level collider: the input `X`, the ablation bit `Z` and the
output `Y`. -/
inductive ColliderVar
  | input
  | ablated
  | output
  deriving DecidableEq

open ColliderVar

section Collider

variable {In Out : Type}

/-- Values of the collider: inputs of the network, a bit, and outputs. -/
abbrev ColliderVal (In Out : Type) : ColliderVar → Type
  | input => In
  | ablated => Bool
  | output => Out

/-- Every variable of the collider has a value. -/
instance colliderVal_nonempty [Nonempty In] [Nonempty Out] (X : ColliderVar) :
    Nonempty (ColliderVal In Out X) := by
  cases X <;> simp only [ColliderVal] <;> infer_instance

/-- **The collider** `X → Y ← Z`. The input defaults to `x₀`, the ablation bit to `false`, and
the output is `F_Y(x, z)`. -/
def collider (x₀ : In) (F : In → Bool → Out) : CausalModel (ColliderVal In Out) :=
  ⟨fun
    | input => fun _ ↦ x₀
    | ablated => fun _ ↦ false
    | output => fun v ↦ F (v input) (v ablated)⟩

/-- The run of the collider under the hard intervention `i`. -/
def runCollider (x₀ : In) (F : In → Bool → Out) (i : PartialSetting (ColliderVal In Out)) :
    TotalSetting (ColliderVal In Out) :=
  let x := (i input).getD x₀
  let z := (i ablated).getD false
  fun
    | input => x
    | ablated => z
    | output => (i output).getD (F x z)

/-- The layer of each collider variable. -/
def ColliderVar.layer : ColliderVar → ℕ
  | input | ablated => 0
  | output => 1

/-- The collider is recursive: the output reads only the input and the ablation bit. -/
theorem collider_isRecursive (x₀ : In) (F : In → Bool → Out) : (collider x₀ F).IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure ColliderVar.layer).wf, ?_⟩
  intro X v w h
  cases X
  · rfl
  · rfl
  · change F (v input) (v ablated) = F (w input) (w ablated)
    rw [h input (by decide), h ablated (by decide)]

/-- The layer-by-layer run solves the collider under any hard intervention. -/
theorem runCollider_mem (x₀ : In) (F : In → Bool → Out) (i : PartialSetting (ColliderVal In Out)) :
    runCollider x₀ F i ∈ ((collider x₀ F).intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runCollider, hX, collider]

/-- Every hard intervention gives the collider exactly one solution, namely `runCollider`. -/
theorem solve_collider [Nonempty In] [Nonempty Out] (x₀ : In) (F : In → Bool → Out)
    (i : PartialSetting (ColliderVal In Out)) :
    ((collider x₀ F).intervene (hard i)).solve = runCollider x₀ F i :=
  CausalModel.solve_eq _ ((collider_isRecursive x₀ F).hard i).existsUnique_solution
    (runCollider_mem x₀ F i)

/-- The high-level input intervention `X := x`. -/
def setInput (x : In) : PartialSetting (ColliderVal In Out) := .single input x

/-- The high-level ablation `Z := 1`. -/
def setAblated : PartialSetting (ColliderVal In Out) := .single ablated true

end Collider

/-! ## The abstraction -/

section Abstraction

variable {VL : Type v} {ValL : VL → Type w} [∀ X, Nonempty (ValL X)] {In Out Hid : Type}
  [Nonempty In] [Nonempty Out] [DecidableEq Hid]

/-- The pieces of an ablation study on a low-level model `L`. -/
structure AblationStudy (ValL : VL → Type w) (In Out Hid : Type) where
  /-- The low-level input intervention for each input. -/
  inputOf : In → PartialSetting ValL
  /-- The ablation, as an interventional on `L`. -/
  ablation : Interventional ValL
  /-- Read the input off a low-level setting. -/
  readIn : TotalSetting ValL → In
  /-- Read the ablated component `H` off a low-level setting. -/
  readHidden : TotalSetting ValL → Hid
  /-- Read the output off a low-level setting. -/
  readOut : TotalSetting ValL → Out

namespace AblationStudy

variable (S : AblationStudy ValL In Out Hid) (L : CausalModel ValL)

/-- The unablated low-level run on input `x`. -/
noncomputable def run (x : In) : TotalSetting ValL := (L.intervene (hard (S.inputOf x))).solve

/-- The ablated low-level run on input `x`. -/
noncomputable def ablatedRun (x : In) : TotalSetting ValL :=
  (L.intervene (hard (S.inputOf x) * S.ablation)).solve

/-- **The map `τ`** of Section 3.5: keep input and output, and set `Z = 1` exactly when the
ablated component differs from its value on the unablated run of the same input. -/
noncomputable def tau (v : TotalSetting ValL) : Option (TotalSetting (ColliderVal In Out)) :=
  some fun
    | input => S.readIn v
    | ablated => decide (S.readHidden v ≠ S.readHidden (S.run L (S.readIn v)))
    | output => S.readOut v

variable {S L}

omit [Nonempty In] [Nonempty Out] in
/-- `τ` gives the high-level setting `(x, z, y)` exactly when it reads input `x`, ablation bit `z`
and output `y`. -/
theorem tau_eq_some_iff (v : TotalSetting ValL) (x : In) (z : Bool) (y : Out) :
    S.tau L v = some (fun | input => x | ablated => z | output => y) ↔
      S.readIn v = x ∧ decide (S.readHidden v ≠ S.readHidden (S.run L (S.readIn v))) = z ∧
        S.readOut v = y := by
  constructor
  · intro h
    have h' := Option.some.inj h
    exact ⟨congrFun h' input, congrFun h' ablated, congrFun h' output⟩
  · rintro ⟨h1, h2, h3⟩
    unfold tau
    congr 1
    funext X
    cases X
    · exact h1
    · exact h2
    · exact h3

/-- **Ablation, plain inputs.** On every input `x`, the low-level run and the collider run
correspond, as long as `F_Y(x, 0)` is the output of `L` on `x`. -/
theorem collider_correspond_input {x₀ : In} {F : In → Bool → Out} (x : In)
    (hu : ∃! v, v ∈ (L.intervene (hard (S.inputOf x))).solutions)
    (hIn : S.readIn (S.run L x) = x) (hF : F x false = S.readOut (S.run L x)) :
    SolutionsCorrespond (S.tau L) L (hard (S.inputOf x)) (collider x₀ F) (hard (setInput x)) := by
  rw [solutionsCorrespond_iff_of_unique hu
    (((collider_isRecursive x₀ F).hard _).existsUnique_solution), solve_collider]
  change S.tau L (S.run L x) = _
  have hrun : runCollider x₀ F (setInput x) =
      (fun | input => x | ablated => false | output => F x false) := by
    funext X
    cases X <;> rfl
  rw [hrun, tau_eq_some_iff, hIn]
  exact ⟨rfl, by simp, hF.symm⟩

/-- **Ablation, ablated inputs** (Section 3.5). On an ablated input `x`, the low-level run and
the collider run with `Z := 1` correspond exactly when two things hold: the ablation changes the
component `H`, and the ablated output is the expected behavior `F_Y(x, 1)`. -/
theorem collider_correspond_ablated_iff {x₀ : In} {F : In → Bool → Out} (x : In)
    (hu : ∃! v, v ∈ (L.intervene (hard (S.inputOf x) * S.ablation)).solutions)
    (hIn : S.readIn (S.ablatedRun L x) = x) :
    SolutionsCorrespond (S.tau L) L (hard (S.inputOf x) * S.ablation) (collider x₀ F)
        (hard (setInput x * setAblated)) ↔
      S.readHidden (S.ablatedRun L x) ≠ S.readHidden (S.run L x) ∧
        S.readOut (S.ablatedRun L x) = F x true := by
  rw [solutionsCorrespond_iff_of_unique hu
    (((collider_isRecursive x₀ F).hard _).existsUnique_solution), solve_collider]
  change S.tau L (S.ablatedRun L x) = _ ↔ _
  have hrun : runCollider x₀ F (setInput x * setAblated) =
      (fun | input => x | ablated => true | output => F x true) := by
    funext X
    cases X <;> rfl
  rw [hrun, tau_eq_some_iff, hIn]
  simp

end AblationStudy

/-! ## Concept erasure and sub-circuit analysis -/

/-- **Concept erasure** (Section 3.5.1). The collider output gives the degraded behavior `A_C(x)`
when the concept is erased and `x` is in the domain of `A_C`, and copies the network otherwise. -/
def erasureMechanism (low : In → Out) (degraded : In → Option Out) (x : In) (z : Bool) : Out :=
  if z then (degraded x).getD (low x) else low x

/-- **Sub-circuit analysis** (Section 3.5.2). The collider output copies the network when no
connection is cut, gives the behavior `B(x)` when the connections outside the circuit are cut and
`x` is in the domain of `B`, and gives `⊥` (here `none`) otherwise. -/
def subcircuitMechanism (low : In → Out) (behavior : In → Option Out) (x : In) (z : Bool) :
    Option Out :=
  if z then behavior x else some (low x)

end Abstraction

end CausalAbstraction
