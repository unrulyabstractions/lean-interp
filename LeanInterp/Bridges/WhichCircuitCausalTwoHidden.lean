import LeanInterp.Bridges.WhichCircuitCausal

/-!
# Bridge: two-hidden-layer patching as causal intervention

`WhichCircuitCausal.lean` reads the sequence's activation patching on a one-hidden-layer network as
Geiger's interchange intervention (Definition 44). This file does the same for networks with two
hidden layers (`WhichCircuit.TwoHiddenModel`), the shape of the toy study's `2 → 3 → 3 → 1`
networks.

**The low-level causal model.** A two-hidden-layer network becomes a causal model with one input
variable, one variable per neuron of the first layer, one variable per neuron of the second layer,
and one output variable (`toCausalModel`). The input variable carries the whole input. A neuron of
the first layer reads the input. A neuron of the second layer reads the whole first layer. The
output reads the second layer. The model is recursive (`toCausalModel_isRecursive`), so every hard
intervention has exactly one solution.

**Patching is interchange intervention.** A node mask `S` is a set of neurons from both layers,
`Finset (N₁ ⊕ N₂)`. The sequence's code patches `S` in layer order. It sets the first-layer neurons
of `S` to their values on `src`. It sets the second-layer neurons of `S` to their values in the
unpatched run on `src`. It recomputes every other second-layer neuron from the patched first layer.
Geiger's interchange intervention with source `src` on the neurons of `S`, on top of the input
`base`, fixes the same neurons to the same values. The model then recomputes the rest. Its unique
solution is the patched run (`solve_interchange`), so the sequence's patchable model is the causal
model's interchange semantics (`toPatchModel_eq_causal`).

The names mirror those of the one-layer file inside the namespace
`Bridges.WhichCircuitCausal.TwoHidden`. `WhichCircuitCausalTwoHiddenIIA.lean` reads sufficiency as
interchange intervention accuracy for the input-copy abstraction on these networks.

## Main declarations

* `NetVar`, `NetVal`, `neuronVar`, `toCausalModel`, `inputSetting`, `patchSetting`,
  `circuitTargets`.
* `toCausalModel_isRecursive`: the model is recursive.
* `solve_patch`, `solve_input`: the runs under an input and a patch.
* `interchange_eq_patchSetting`, `solve_interchange`: an interchange intervention is a patch.
* `causalPatchModel`, `toPatchModel_eq_causal`: the sequence's patchable model is the causal
  model's interchange semantics.
-/

namespace Bridges.WhichCircuitCausal.TwoHidden

open CausalAbstraction WhichCircuit

/-! ## The network as a causal model -/

/-- The variables of the causal model of a two-hidden-layer network: one input variable, one
variable per neuron of each hidden layer, and one output variable. -/
inductive NetVar (N₁ N₂ : Type*) where
  /-- The input variable. Its value is the whole input. -/
  | input : NetVar N₁ N₂
  /-- The neuron `n` of the first hidden layer. -/
  | first (n : N₁) : NetVar N₁ N₂
  /-- The neuron `n` of the second hidden layer. -/
  | second (n : N₂) : NetVar N₁ N₂
  /-- The output logit. -/
  | output : NetVar N₁ N₂

/-- The values of each variable: an input in `X`, and a real number for every neuron and for the
output logit. -/
-- Reducible, so that `simp` sees `NetVal X N₁ N₂ .input` as `X`.
@[reducible] def NetVal (X : Type) (N₁ N₂ : Type*) : NetVar N₁ N₂ → Type
  | .input => X
  | .first _ => ℝ
  | .second _ => ℝ
  | .output => ℝ

/-- Every variable has a value, once the input type has one. -/
instance instNonemptyNetVal {X : Type} [Nonempty X] {N₁ N₂ : Type*} :
    ∀ v : NetVar N₁ N₂, Nonempty (NetVal X N₁ N₂ v)
  | .input => ‹Nonempty X›
  | .first _ => ⟨(0 : ℝ)⟩
  | .second _ => ⟨(0 : ℝ)⟩
  | .output => ⟨(0 : ℝ)⟩

/-- The variable of a neuron of the node mask's type: `inl n` is the first-layer neuron `n`, and
`inr n` is the second-layer neuron `n`. -/
def neuronVar {N₁ N₂ : Type*} : N₁ ⊕ N₂ → NetVar N₁ N₂
  | .inl n => .first n
  | .inr n => .second n

variable {X : Type} {N₁ N₂ : Type*}

/-- **The low-level causal model of a two-hidden-layer network.** The input variable has a
constant mechanism, the default input; an input intervention overrides it. First-layer neuron `n`
computes `first x n` on the input `x`. Second-layer neuron `n` computes `second h n` from the
first-layer vector `h`. The output computes the readout of the second layer. -/
def toCausalModel [Inhabited X] (M : TwoHiddenModel X N₁ N₂) : CausalModel (NetVal X N₁ N₂) where
  mech
    | .input => fun _ ↦ (default : X)
    | .first n => fun v ↦ M.first (v .input) n
    | .second n => fun v ↦ M.second (fun m ↦ v (.first m)) n
    | .output => fun v ↦ M.readout fun n ↦ v (.second n)

/-- The total setting with input `x`, first-layer vector `h₁`, second-layer vector `h₂`, and the
logit the readout computes from `h₂`. -/
def runSetting (M : TwoHiddenModel X N₁ N₂) (x : X) (h₁ : N₁ → ℝ) (h₂ : N₂ → ℝ) :
    TotalSetting (NetVal X N₁ N₂)
  | .input => x
  | .first n => h₁ n
  | .second n => h₂ n
  | .output => M.readout h₂

/-- The hard intervention that sets the input variable to `x`. -/
def inputSetting (x : X) : PartialSetting (NetVal X N₁ N₂)
  | .input => some x
  | _ => none

variable [DecidableEq N₁] [DecidableEq N₂]

/-- The hard intervention that sets each neuron of `S` to a given value: first-layer neuron `n` to
`a₁ n`, and second-layer neuron `n` to `a₂ n`. -/
def patchSetting (S : Finset (N₁ ⊕ N₂)) (a₁ : N₁ → ℝ) (a₂ : N₂ → ℝ) :
    PartialSetting (NetVal X N₁ N₂)
  | .input => none
  | .first n => if Sum.inl n ∈ S then some (a₁ n) else none
  | .second n => if Sum.inr n ∈ S then some (a₂ n) else none
  | .output => none

/-- The target sets of an interchange intervention (Geiger, Definition 44) with one source: the
neurons of `S` in both layers. The value `some 0` means "copy this variable from the single source
run", and `none` means "leave it alone". -/
def circuitTargets (S : Finset (N₁ ⊕ N₂)) : NetVar N₁ N₂ → Option (Fin 1)
  | .first n => if Sum.inl n ∈ S then some 0 else none
  | .second n => if Sum.inr n ∈ S then some 0 else none
  | _ => none

/-- Patching no neuron is the empty intervention. -/
theorem patchSetting_empty (a₁ : N₁ → ℝ) (a₂ : N₂ → ℝ) :
    patchSetting (X := X) (∅ : Finset (N₁ ⊕ N₂)) a₁ a₂ = 1 := by
  ext v
  cases v <;> simp [patchSetting, PartialSetting.one_apply]

omit [DecidableEq N₁] [DecidableEq N₂] in
/-- The order of evaluation: the input, the first layer, the second layer, then the output. -/
def rank : NetVar N₁ N₂ → ℕ
  | .input => 0
  | .first _ => 1
  | .second _ => 2
  | .output => 3

omit [DecidableEq N₁] [DecidableEq N₂] in
/-- **The network's causal model is recursive**: each mechanism reads only variables of lower
rank. So every hard intervention leaves exactly one solution (`CausalModel.IsRecursive.hard`). -/
theorem toCausalModel_isRecursive [Inhabited X] (M : TwoHiddenModel X N₁ N₂) :
    (toCausalModel M).IsRecursive := by
  refine ⟨InvImage (· < ·) rank, InvImage.wf rank Nat.lt_wfRel.wf, fun Y v w hvw ↦ ?_⟩
  cases Y with
  | input => rfl
  | first n =>
    change M.first (v .input) n = M.first (w .input) n
    rw [hvw .input (by simp [InvImage, rank])]
  | second n =>
    change M.second (fun m ↦ v (.first m)) n = M.second (fun m ↦ w (.first m)) n
    congr 2
    funext m
    exact hvw (.first m) (by simp [InvImage, rank])
  | output =>
    change M.readout (fun n ↦ v (.second n)) = M.readout (fun n ↦ w (.second n))
    congr 1
    funext n
    exact hvw (.second n) (by simp [InvImage, rank])

/-! ## Runs under an input and a patch -/

/-- The first layer of the run on `x` with the first-layer neurons of `S` set to `a₁`. -/
def patchedFirstWith (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂)) (a₁ : N₁ → ℝ) (x : X) :
    N₁ → ℝ :=
  fun n ↦ if Sum.inl n ∈ S then a₁ n else M.first x n

/-- The second layer of the run on `x` with the neurons of `S` set to `a₁` and `a₂`. A
second-layer neuron of `S` takes its value in `a₂`. Every other one is recomputed from the patched
first layer. -/
def patchedSecondWith (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂)) (a₁ : N₁ → ℝ)
    (a₂ : N₂ → ℝ) (x : X) : N₂ → ℝ :=
  fun n ↦ if Sum.inr n ∈ S then a₂ n else M.second (patchedFirstWith M S a₁ x) n

/-- The setting of the patched run solves the model under "input `x`, then the neurons of `S` set
to `a₁` and `a₂`" (the intervention `inputSetting x * patchSetting S a₁ a₂`). -/
theorem runSetting_mem_solutions [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (x : X)
    (S : Finset (N₁ ⊕ N₂)) (a₁ : N₁ → ℝ) (a₂ : N₂ → ℝ) :
    runSetting M x (patchedFirstWith M S a₁ x) (patchedSecondWith M S a₁ a₂ x) ∈
      ((toCausalModel M).intervene (hard (inputSetting x * patchSetting S a₁ a₂))).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun Y y hY ↦ ?_, fun Y hY ↦ ?_⟩
  -- Fixed variables take their fixed values.
  · cases Y with
    | input => simpa [PartialSetting.mul_apply, patchSetting, inputSetting, runSetting] using hY
    | first n =>
      by_cases hn : Sum.inl n ∈ S <;>
        simp_all [PartialSetting.mul_apply, patchSetting, inputSetting, runSetting,
          patchedFirstWith]
    | second n =>
      by_cases hn : Sum.inr n ∈ S <;>
        simp_all [PartialSetting.mul_apply, patchSetting, inputSetting, runSetting,
          patchedSecondWith]
    | output => simp [PartialSetting.mul_apply, patchSetting, inputSetting] at hY
  -- Free variables satisfy their mechanisms.
  · cases Y with
    | input => simp [PartialSetting.mul_apply, patchSetting, inputSetting] at hY
    | first n =>
      have hn : Sum.inl n ∉ S := by
        intro hn
        simp [PartialSetting.mul_apply, patchSetting, inputSetting, hn] at hY
      change patchedFirstWith M S a₁ x n = M.first x n
      simp only [patchedFirstWith, hn, ite_false]
    | second n =>
      have hn : Sum.inr n ∉ S := by
        intro hn
        simp [PartialSetting.mul_apply, patchSetting, inputSetting, hn] at hY
      change patchedSecondWith M S a₁ a₂ x n = M.second (patchedFirstWith M S a₁ x) n
      simp only [patchedSecondWith, hn, ite_false]
    | output => rfl

/-- **The run under an input and a patch.** Under "input `x`, then the neurons of `S` set to `a₁`
and `a₂`", the unique solution is the patched run: the first layer `patchedFirstWith`, the second
layer `patchedSecondWith`, and the readout of that second layer as output. -/
theorem solve_patch [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (x : X) (S : Finset (N₁ ⊕ N₂))
    (a₁ : N₁ → ℝ) (a₂ : N₂ → ℝ) :
    ((toCausalModel M).intervene (hard (inputSetting x * patchSetting S a₁ a₂))).solve =
      runSetting M x (patchedFirstWith M S a₁ x) (patchedSecondWith M S a₁ a₂ x) :=
  CausalModel.solve_eq _ ((toCausalModel_isRecursive M).hard _).existsUnique_solution
    (runSetting_mem_solutions M x S a₁ a₂)

omit [DecidableEq N₁] [DecidableEq N₂] in
/-- **The run on an input.** Under the input intervention `x` alone, the unique solution has the
network's two hidden layers and its logit on `x`. -/
theorem solve_input [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (x : X) :
    ((toCausalModel M).intervene (hard (inputSetting x))).solve =
      runSetting M x (M.first x) (M.second (M.first x)) := by
  classical
  have h := solve_patch M x ∅ 0 0
  rw [patchSetting_empty, mul_one] at h
  rw [h]
  rfl

/-! ## Patching is interchange intervention -/

/-- **The interchange intervention on a node mask is a patch.** Geiger's interchange intervention
(Definition 44) with the single source "input `src`" on the neurons of `S` fixes each of them to
its value in the unpatched run on `src`. -/
theorem interchange_eq_patchSetting [Inhabited X] (M : TwoHiddenModel X N₁ N₂)
    (S : Finset (N₁ ⊕ N₂)) (src : X) :
    interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting src) (circuitTargets S) =
      patchSetting S (M.first src) (M.second (M.first src)) := by
  ext v
  cases v with
  | input => rfl
  | first n =>
    by_cases hn : Sum.inl n ∈ S <;>
      simp [interchangeIntervention, circuitTargets, patchSetting, hn, solve_input, runSetting]
  | second n =>
    by_cases hn : Sum.inr n ∈ S <;>
      simp [interchangeIntervention, circuitTargets, patchSetting, hn, solve_input, runSetting]
  | output => rfl

/-- **Patching is interchange intervention.** Run the network's causal model on `base` with the
interchange intervention that copies the neurons of `S` from the run on `src`. The unique solution
has the first layer `patchedFirst S src base` and the second layer `patchedSecond S src base` of
the sequence's patched run (`WhichCircuit.TwoHiddenModel`). -/
theorem solve_interchange [Inhabited X] (M : TwoHiddenModel X N₁ N₂) (S : Finset (N₁ ⊕ N₂))
    (src base : X) :
    ((toCausalModel M).intervene (hard (inputSetting base *
      interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting src)
        (circuitTargets S)))).solve =
      runSetting M base (M.patchedFirst S src base) (M.patchedSecond S src base) := by
  rw [interchange_eq_patchSetting, solve_patch]
  rfl

/-- The patchable model that any causal model on the variables `NetVar N₁ N₂` defines. The logit
on `x` is the output under the input intervention `x`. The patched logit is the output under the
interchange intervention from `src` on the neurons of `S`, on top of the input `base`. -/
noncomputable def causalPatchModel [Nonempty X] (L : CausalModel (NetVal X N₁ N₂)) :
    PatchModel X (N₁ ⊕ N₂) where
  logit x := (L.intervene (hard (inputSetting x))).solve .output
  patched S src base := (L.intervene (hard (inputSetting base *
    interchangeIntervention L (fun _ ↦ inputSetting src) (circuitTargets S)))).solve .output

/-- **The sequence's two-layer patching is Geiger's interchange semantics.** The patchable model of
a two-hidden-layer network, which every counterfactual score of the sequence reads, equals the
patchable model of its causal model. So sufficiency, necessity, completeness and independence on
node masks that span both layers are scores of interchange interventions (Geiger, Definition 44)
on `toCausalModel M`. -/
theorem toPatchModel_eq_causal [Inhabited X] (M : TwoHiddenModel X N₁ N₂) :
    M.toPatchModel = causalPatchModel (toCausalModel M) := by
  simp only [causalPatchModel, solve_input, solve_interchange]
  rfl

end Bridges.WhichCircuitCausal.TwoHidden
