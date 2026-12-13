import LeanInterp.WhichCircuit
import LeanInterp.CausalAbstraction

/-!
# Bridge: "Which Circuit is it?" patching as causal intervention

The sequence "Which Circuit is it?" scores a subcircuit by **activation patching**: run the full
network on one input while some hidden neurons take the values they have on another input
(`WhichCircuit.PatchModel`). Geiger et al. call this experiment an **interchange intervention**
(Definition 44): a hard intervention that fixes some variables of a causal model to their values
in the solution on a source input. This file makes the two the same experiment.

**Geiger's vocabulary.** A causal model gives each variable a **mechanism**: a function that
computes the variable's value from the values of all variables. A **solution** is an assignment
in which every variable equals what its mechanism computes. A **hard intervention** replaces the
mechanisms of some variables by constants. We compose interventions with `*`: in `i * j`, `i` acts
first and `j` wins where both fix a variable. A model is **recursive** when its variables can be
ordered so that each mechanism reads only earlier variables; then it has exactly one solution.

**The low-level causal model.** A one-hidden-layer network becomes a causal model with one input
variable, one variable per hidden neuron and one output variable (`toCausalModel`). The input
variable carries the whole input. Its mechanism is a constant, and a hard intervention
(`inputSetting x`) sets it to the input `x`. Hidden neuron `n` computes its activation from the
input. The output reads the hidden layer. The model is recursive (`toCausalModel_isRecursive`), so
every hard intervention has exactly one solution.

**Patching is interchange intervention.** A **node mask** is a set `S` of hidden neurons. The
sequence's patchable model (`WhichCircuit.PatchModel`) has two functions: the logit on an input,
and the patched logit on `base` with the neurons of `S` copied from the run on `src`. Every
counterfactual score of the sequence (sufficiency, necessity, completeness, independence, defined
in `WhichCircuit/Scores.lean`) reads only these two functions. The interchange intervention with
source `src` on the hidden neurons of `S`, on top of the input `base`, ends with the hidden vector
that is `src`'s on `S` and `base`'s elsewhere (`solve_interchange`). Its output is the sequence's
patched logit. So the sequence's patchable model is exactly the causal model's interchange
semantics (`toPatchModel_eq_causal`). Every counterfactual score of the sequence is a score of
interchange interventions in Geiger's sense.

`WhichCircuitCausalIIA.lean` reads sufficiency as interchange intervention accuracy for the
input-copy abstraction, and `WhichCircuitCausalIdentifiability.lean` connects the sequence's
non-identifiability results to Méloux et al.'s notion of identifiability.
`WhichCircuitCausalTwoHidden.lean` and `WhichCircuitCausalTwoHiddenIIA.lean` extend the causal model
and the IIA reading to networks with two hidden layers.

## Main declarations

* `NetVar`, `NetVal`, `toCausalModel`, `inputSetting`, `patchSetting`, `circuitTargets`.
* `toCausalModel_isRecursive`: the model is recursive.
* `solve_patch`, `solve_input`: the runs under an input and a patch.
* `interchange_eq_patchSetting`, `solve_interchange`: an interchange intervention is a patch.
* `causalPatchModel`, `toPatchModel_eq_causal`: the sequence's patchable model is the causal
  model's interchange semantics.
-/

namespace Bridges.WhichCircuitCausal

open CausalAbstraction WhichCircuit

/-! ## The network as a causal model -/

/-- The variables of the causal model of a one-hidden-layer network: one input variable, one
variable per hidden neuron, and one output variable. -/
inductive NetVar (N : Type*) where
  /-- The input variable. Its value is the whole input. -/
  | input : NetVar N
  /-- The hidden neuron `n`. -/
  | hidden (n : N) : NetVar N
  /-- The output logit. -/
  | output : NetVar N

/-- The values of each variable: an input in `X`, and a real number for every neuron and for the
output logit. -/
-- Reducible, so that `simp` sees `NetVal X N .input` as `X`.
@[reducible] def NetVal (X : Type) (N : Type*) : NetVar N → Type
  | .input => X
  | .hidden _ => ℝ
  | .output => ℝ

/-- Every variable has a value, once the input type has one. -/
instance instNonemptyNetVal {X : Type} [Nonempty X] {N : Type*} :
    ∀ v : NetVar N, Nonempty (NetVal X N v)
  | .input => ‹Nonempty X›
  | .hidden _ => ⟨(0 : ℝ)⟩
  | .output => ⟨(0 : ℝ)⟩

variable {X : Type} {N : Type*}

/-- **The low-level causal model of a one-hidden-layer network.** The input variable has a
constant mechanism, the default input; an input intervention overrides it. Hidden neuron `n`
computes its activation `hidden x n` on the input `x`. The output computes the readout of the
hidden layer. -/
noncomputable def toCausalModel [Inhabited X] (M : OneHiddenModel X N) :
    CausalModel (NetVal X N) where
  mech
    | .input => fun _ ↦ (default : X)
    | .hidden n => fun v ↦ M.hidden (v .input) n
    | .output => fun v ↦ M.readout fun n ↦ v (.hidden n)

/-- The total setting with input `x`, hidden activations `h`, and the logit the readout computes
from `h`. -/
def runSetting (M : OneHiddenModel X N) (x : X) (h : N → ℝ) : TotalSetting (NetVal X N)
  | .input => x
  | .hidden n => h n
  | .output => M.readout h

/-- The hard intervention that sets the input variable to `x`. -/
def inputSetting (x : X) : PartialSetting (NetVal X N)
  | .input => some x
  | .hidden _ => none
  | .output => none

variable [DecidableEq N]

/-- The hard intervention that sets each hidden neuron `n` of `S` to the value `a n`. -/
def patchSetting (S : Finset N) (a : N → ℝ) : PartialSetting (NetVal X N)
  | .input => none
  | .hidden n => if n ∈ S then some (a n) else none
  | .output => none

/-- The target sets of an interchange intervention (Geiger, Definition 44) with one source: the
hidden neurons of `S`. The value `some 0` means "copy this variable from the single source run",
and `none` means "leave it alone". -/
def circuitTargets (S : Finset N) : NetVar N → Option (Fin 1)
  | .hidden n => if n ∈ S then some 0 else none
  | _ => none

/-- Patching no neuron is the empty intervention. -/
theorem patchSetting_empty (a : N → ℝ) : patchSetting (X := X) (∅ : Finset N) a = 1 := by
  ext v
  cases v <;> simp [patchSetting, PartialSetting.one_apply]

omit [DecidableEq N] in
/-- The order of evaluation: the input, then the hidden layer, then the output. -/
def rank : NetVar N → ℕ
  | .input => 0
  | .hidden _ => 1
  | .output => 2

omit [DecidableEq N] in
/-- **The network's causal model is recursive**: each mechanism reads only variables of lower
rank. So every hard intervention leaves exactly one solution (`CausalModel.IsRecursive.hard`). -/
theorem toCausalModel_isRecursive [Inhabited X] (M : OneHiddenModel X N) :
    (toCausalModel M).IsRecursive := by
  refine ⟨InvImage (· < ·) rank, InvImage.wf rank Nat.lt_wfRel.wf, fun Y v w hvw ↦ ?_⟩
  cases Y with
  | input => rfl
  | hidden n =>
    change M.hidden (v .input) n = M.hidden (w .input) n
    rw [hvw .input (by simp [InvImage, rank])]
  | output =>
    change M.readout (fun n ↦ v (.hidden n)) = M.readout (fun n ↦ w (.hidden n))
    congr 1
    funext n
    exact hvw (.hidden n) (by simp [InvImage, rank])

/-- The setting with input `x` and hidden vector `merge S a (hidden x)` solves the model under
"input `x`, then neurons of `S` set to `a`" (the intervention `inputSetting x * patchSetting S a`).
Here `merge S a h` is `a` on `S` and `h` elsewhere. -/
theorem runSetting_mem_solutions [Inhabited X] (M : OneHiddenModel X N) (x : X) (S : Finset N)
    (a : N → ℝ) : runSetting M x (merge S a (M.hidden x)) ∈
      ((toCausalModel M).intervene (hard (inputSetting x * patchSetting S a))).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun Y y hY ↦ ?_, fun Y hY ↦ ?_⟩
  -- Fixed variables take their fixed values.
  · cases Y with
    | input => simpa [PartialSetting.mul_apply, patchSetting, inputSetting, runSetting] using hY
    | hidden n =>
      by_cases hn : n ∈ S <;>
        simp_all [PartialSetting.mul_apply, patchSetting, inputSetting, runSetting, merge]
    | output => simp [PartialSetting.mul_apply, patchSetting, inputSetting] at hY
  -- Free variables satisfy their mechanisms.
  · cases Y with
    | input => simp [PartialSetting.mul_apply, patchSetting, inputSetting] at hY
    | hidden n =>
      have hn : n ∉ S := by
        intro hn
        simp [PartialSetting.mul_apply, patchSetting, inputSetting, hn] at hY
      change merge S a (M.hidden x) n = M.hidden x n
      simp only [merge, hn, ite_false]
    | output => rfl

/-- **The run under an input and a patch.** Under "input `x`, then the neurons of `S` set to
`a`", the unique solution has input `x`, hidden vector `merge S a (hidden x)`, and the readout of
that vector as output. -/
theorem solve_patch [Inhabited X] (M : OneHiddenModel X N) (x : X) (S : Finset N) (a : N → ℝ) :
    ((toCausalModel M).intervene (hard (inputSetting x * patchSetting S a))).solve =
      runSetting M x (merge S a (M.hidden x)) :=
  CausalModel.solve_eq _ ((toCausalModel_isRecursive M).hard _).existsUnique_solution
    (runSetting_mem_solutions M x S a)

omit [DecidableEq N] in
/-- **The run on an input.** Under the input intervention `x` alone, the unique solution has the
network's hidden activations and logit on `x`. -/
theorem solve_input [Inhabited X] (M : OneHiddenModel X N) (x : X) :
    ((toCausalModel M).intervene (hard (inputSetting x))).solve = runSetting M x (M.hidden x) := by
  classical
  have h := solve_patch M x ∅ 0
  rw [patchSetting_empty, mul_one] at h
  have hmerge : merge ∅ 0 (M.hidden x) = M.hidden x := by
    funext n
    simp [merge]
  rw [h, hmerge]

/-- **The interchange intervention on a node mask is a patch.** Geiger's interchange intervention
(Definition 44) with the single source "input `src`" on the hidden neurons of `S` fixes each of
them to its activation on `src`. -/
theorem interchange_eq_patchSetting [Inhabited X] (M : OneHiddenModel X N) (S : Finset N)
    (src : X) : interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting src)
      (circuitTargets S) = patchSetting S (M.hidden src) := by
  ext v
  cases v with
  | input => rfl
  | hidden n =>
    by_cases hn : n ∈ S
    · simp [interchangeIntervention, circuitTargets, patchSetting, hn, solve_input, runSetting]
    · simp [interchangeIntervention, circuitTargets, patchSetting, hn]
  | output => rfl

/-- **Patching is interchange intervention.** Run the network's causal model on `base` with the
interchange intervention that copies the hidden neurons of `S` from the run on `src`. The unique
solution has hidden vector `merge S (hidden src) (hidden base)`: `src`'s activations on `S`,
`base`'s elsewhere. This is the hidden vector of the sequence's patched run. -/
theorem solve_interchange [Inhabited X] (M : OneHiddenModel X N) (S : Finset N) (src base : X) :
    ((toCausalModel M).intervene (hard (inputSetting base *
      interchangeIntervention (toCausalModel M) (fun _ ↦ inputSetting src)
        (circuitTargets S)))).solve =
      runSetting M base (merge S (M.hidden src) (M.hidden base)) := by
  rw [interchange_eq_patchSetting, solve_patch]

/-- The patchable model that any causal model on the variables `NetVar N` defines. The logit on
`x` is the output under the input intervention `x`. The patched logit is the output under the
interchange intervention from `src` on the hidden neurons of `S`, on top of the input `base`. -/
noncomputable def causalPatchModel [Nonempty X] (L : CausalModel (NetVal X N)) :
    PatchModel X N where
  logit x := (L.intervene (hard (inputSetting x))).solve .output
  patched S src base := (L.intervene (hard (inputSetting base *
    interchangeIntervention L (fun _ ↦ inputSetting src) (circuitTargets S)))).solve .output

/-- **The sequence's patching semantics is Geiger's interchange semantics.** The patchable model
of a one-hidden-layer network, which every counterfactual score of the sequence reads, equals the
patchable model of its causal model. So sufficiency, necessity, completeness and independence are
scores of interchange interventions (Geiger, Definition 44) on `toCausalModel M`. -/
theorem toPatchModel_eq_causal [Inhabited X] (M : OneHiddenModel X N) :
    M.toPatchModel = causalPatchModel (toCausalModel M) := by
  simp only [causalPatchModel, solve_input, solve_interchange]
  rfl

end Bridges.WhichCircuitCausal
