import LeanInterp.Identifiability.XorCircuits

/-!
# Question (ii): the interpretation of a circuit is not unique (Méloux et al., Section 3, Table 1)

After the circuit, the where-then-what strategy interprets it. Each circuit neuron gets a
threshold that turns its activation into a bit, and a logic gate that computes this bit from the
bits of its parents in the circuit. The interpretation is valid when the mapping is consistent
(Definition 3) on the activations the data produce. The paper finds 24 valid interpretations of
one circuit (Table 1), and 535.8 per perfect circuit on average in its XOR network (Section 3).

We interpret the full circuit of `xorNet` with the threshold `1/2` on every neuron.
On the data, `g` reads as `a ∨ b`, `k` as `a ∧ b`, `g'` as `a ∨ b`, `k'` as `a ∧ b` and `y` as
`a xor b`. The parents of `g'` are `g` and `k`. On the data their bits are `(0, 0)`, `(1, 0)`
and `(1, 1)`, never `(0, 1)`. So the gate of `g'` is fixed on three patterns and free on the
fourth. Both `OR` and the projection `A` (the gate that returns its first input) fit. This is the
difference between rows 1 and 3 of the paper's Table 1 (`OR` versus `A` at neuron `(2, 1)`).
The two gate assignments are different algorithms, and each is consistent with the circuit.

## Main declarations

* `XorUnit`, `XorUnit.neuron`: the circuit's neurons as high-level variables.
* `thresholdMapping`: every neuron read with the threshold `1/2`.
* `xorGates`: the gate assignment, with the gate of `g'` as a parameter.
* `xorGates_isInterpretation`: both `OR` and `A` at `g'` give valid interpretations.
* `interpretation_not_identifiable`: question (ii) has the answer "no".
* `whereThenWhat_not_identifiable`: the where-then-what strategy is not identifiable.
-/

namespace Identifiability

/-- The neurons of the XOR network, as variables of an interpretation: the inputs `a` and `b`,
the hidden neurons `g`, `k`, `g'`, `k'`, and the output `y`. -/
inductive XorUnit
  | a
  | b
  | g
  | k
  | g'
  | k'
  | y
  deriving DecidableEq

namespace XorUnit

/-- The neuron of the XOR network that each variable sits on. -/
def neuron : XorUnit → Neuron
  | a => (0, 0)
  | b => (0, 1)
  | g => (1, 0)
  | k => (1, 1)
  | g' => (2, 0)
  | k' => (2, 1)
  | y => (3, 0)

/-- The parents of each variable in the full circuit: the variables on the previous layer. -/
def parents : XorUnit → Set XorUnit
  | a | b => ∅
  | g | k => {a, b}
  | g' | k' => {g, k}
  | y => {g', k'}

end XorUnit

open XorUnit

/-- Reading an activation as a bit with the threshold `1/2` is surjective. -/
theorem threshold_surjective (n : Neuron) :
    Function.Surjective fun f : ({n} : Set Neuron) → ℝ ↦ decide ((1 : ℝ) / 2 < f ⟨n, rfl⟩) := by
  intro v
  cases v
  · exact ⟨fun _ ↦ 0, by norm_num⟩
  · exact ⟨fun _ ↦ 1, by norm_num⟩

/-- **The threshold mapping** (Definition 2): every variable reads its own neuron as the bit
`1` exactly when the activation exceeds `1/2`. -/
noncomputable def thresholdMapping : Mapping Neuron XorUnit fun _ ↦ Bool where
  group u := {u.neuron}
  read u f := decide ((1 : ℝ) / 2 < f ⟨u.neuron, rfl⟩)
  read_surjective u := threshold_surjective u.neuron

/-- The threshold mapping reads a state at a variable by comparing its neuron with `1/2`. -/
theorem thresholdMapping_value (u : XorUnit) (h : Neuron → ℝ) :
    thresholdMapping.value u h = decide ((1 : ℝ) / 2 < h u.neuron) :=
  rfl

/-- **The gate assignment** of the interpretation, with the gate `gPrime` of `g'` as a parameter.
`g` is `a ∨ b`, `k` is `a ∧ b`, `g'` is `gPrime g k`, `k'` is `g ∧ k`, and `y` is `g' ∧ ¬k'`.
The inputs have no parents and a constant gate. -/
def xorGates (gPrime : Bool → Bool → Bool) : GateAlgorithm XorUnit fun _ ↦ Bool where
  parents := XorUnit.parents
  gate u v := match u with
    | a | b => false
    | g => v a || v b
    | k => v a && v b
    | g' => gPrime (v g) (v k)
    | k' => v g && v k
    | y => v g' && !v k'
  gate_local u v w hvw := by
    cases u <;> simp_all [XorUnit.parents]

/-- The full circuit's edges between the variables' neurons are exactly the parent relation. -/
theorem mem_fullCircuit_edges (u p : XorUnit) :
    p ∈ XorUnit.parents u ↔ (p.neuron, u.neuron) ∈ fullCircuit.edges := by
  cases u <;> cases p <;> simp [XorUnit.parents, XorUnit.neuron, fullCircuit, MLP.graph]

/-- The activation of each variable's neuron in the full circuit on the bits `(p, q)`. -/
theorem fullCircuit_state (p q : Bool) (u : XorUnit) :
    xorNet.circuitState fullCircuit (bitInput (p, q)) u.neuron =
      let s : ℝ := (if p then 1 else 0) + (if q then 1 else 0)
      match u with
      | a => if p then 1 else 0
      | b => if q then 1 else 0
      | g => relu s
      | k => relu (-1 + s)
      | g' => relu (relu s + -relu (-1 + s))
      | k' => relu (relu (-1 + s))
      | y => relu (relu s + -relu (-1 + s)) + -2 * relu (relu (-1 + s)) := by
  cases u <;>
  · simp only [MLP.circuitState, XorUnit.neuron, xorNet_stateWith_y, xorNet_stateWith_g',
      xorNet_stateWith_k', xorNet_stateWith_g, xorNet_stateWith_k, xorNet_stateWith_input]
    simp [fullCircuit, MLP.graph, bitInput]

/-- **Both gates at `g'` give valid interpretations.** With the threshold mapping, the gate
assignment is consistent on the full circuit's states on the data whenever the gate of `g'`
returns `0` on `(0, 0)` and `1` on `(1, 0)` and `(1, 1)`. The value on `(0, 1)`, which the data
never produce, is free. -/
theorem xorGates_isInterpretation {gPrime : Bool → Bool → Bool} (h00 : gPrime false false = false)
    (h10 : gPrime true false = true) (h11 : gPrime true true = true) :
    xorNet.IsInterpretation fullCircuit xorData XorUnit.neuron (xorGates gPrime)
      thresholdMapping := by
  refine ⟨fun u ↦ ⟨?_, rfl⟩, fun u p ↦ mem_fullCircuit_edges u p, ?_⟩
  · cases u <;> simp [fullCircuit, xorNodes, XorUnit.neuron]
  · rintro _ ⟨⟨p, q⟩, -, rfl⟩ u hu
    simp only [thresholdMapping_value, fullCircuit_state, xorGates]
    cases u
    case a | b => simp [xorGates, XorUnit.parents] at hu
    all_goals cases p <;> cases q <;> norm_num [relu, h00, h10, h11]

/-- The interpretation with `OR` at `g'`. -/
def orInterpretation : GateAlgorithm XorUnit fun _ ↦ Bool := xorGates (· || ·)

/-- The interpretation with the projection `A` at `g'`: `g'` copies `g`. -/
def projInterpretation : GateAlgorithm XorUnit fun _ ↦ Bool := xorGates fun p _ ↦ p

/-- The two interpretations are different algorithms: on the pattern `g = 0`, `k = 1`, the gate of
`g'` gives `1` in one and `0` in the other. -/
theorem orInterpretation_ne_projInterpretation : orInterpretation ≠ projInterpretation := by
  intro h
  have := congrArg (fun A : GateAlgorithm XorUnit (fun _ ↦ Bool) ↦
    A.gate g' fun u ↦ decide (u = k)) h
  simp [orInterpretation, projInterpretation, xorGates] at this

/-- **Sanity check of `ConsistentOn.relabel`.** Swapping the two values of `g'` in the gates and
in the read-out of the OR interpretation gives another interpretation that is consistent on the
data. The paper's search counts the two as one. -/
theorem orInterpretation_relabel_consistent :
    ConsistentOn (orInterpretation.relabel .g' Equiv.boolNot)
      (thresholdMapping.relabel .g' Equiv.boolNot)
      (xorNet.circuitStates fullCircuit xorData) :=
  (xorGates_isInterpretation rfl rfl rfl).2.2.relabel .g' _

/-- **Question (ii): the interpretation of a circuit is not unique.** The full circuit of the XOR
network has two consistent interpretations with different gates at `g'`. -/
theorem interpretation_not_identifiable :
    ¬ Identifiable fun e : GateAlgorithm XorUnit (fun _ ↦ Bool) ×
        Mapping Neuron XorUnit (fun _ ↦ Bool) ↦
      xorNet.IsInterpretation fullCircuit xorData XorUnit.neuron e.1 e.2 := by
  refine not_identifiable_iff.2 ⟨(orInterpretation, thresholdMapping),
    (projInterpretation, thresholdMapping),
    xorGates_isInterpretation (gPrime := (· || ·)) rfl rfl rfl,
    xorGates_isInterpretation (gPrime := fun p _ ↦ p) rfl rfl rfl, ?_⟩
  intro h
  exact orInterpretation_ne_projInterpretation (congrArg Prod.fst h)

/-- **The where-then-what strategy is not identifiable** on the XOR network. Both of its steps
fail: two perfect circuits exist (question (i)) and the full circuit has two interpretations
(question (ii)). -/
theorem whereThenWhat_not_identifiable :
    ¬ Identifiable (WhereThenWhat xorNet xorData xorOut XorUnit.neuron
      (Val := fun _ ↦ Bool)) := by
  intro h
  exact interpretation_not_identifiable (Identifiable.of_pairs_right
    (P := xorNet.IsPerfectCircuit xorData xorOut)
    (Q := fun C (e : GateAlgorithm XorUnit (fun _ ↦ Bool) ×
      Mapping Neuron XorUnit (fun _ ↦ Bool)) ↦
        xorNet.IsInterpretation C xorData XorUnit.neuron e.1 e.2) h
    fullCircuit_isPerfect)

end Identifiability
