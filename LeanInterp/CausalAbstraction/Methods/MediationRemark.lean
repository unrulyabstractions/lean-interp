import LeanInterp.CausalAbstraction.Methods.Mediation

/-!
# Complete mediation and the missing direct edge (Geiger et al., Remark 53)

Remark 53 says that two statements are equivalent for a network `L` with inputs, a hidden vector
and outputs, and the chain model `H` that abstracts it (`chainModel`, `Methods/Mediation.lean`).

1. The hidden vector **completely mediates** the effect of the inputs on the outputs: for all
   inputs `x, x'`, the indirect effect through the hidden vector equals the total effect
   (Definition 52). We call this `CompletelyMediates`.
2. In `H`, the input variable `X` is not a parent of the output variable `Y`
   (`NoDirectEdge`). The paper prints "X is not a child of Y", but its figure shows the chain
   `X → Z → Y`; we read the condition as "no direct edge from `X` to `Y`".

We prove what is true of this claim.
* (2) implies (1) (`completelyMediates_of_noDirectEdge`).
* (1) says that the output does not depend on the input once the hidden vector is fixed to a value
  that some input produces (`completelyMediates_iff`). (2) says the same for every hidden value
  (`noDirectEdge_iff`). So (1) implies (2) when every hidden value is produced by some input
  (`noDirectEdge_of_completelyMediates`, and the equivalence `remark53`).
* Without that hypothesis the converse fails. In `ThreeNeuron.deadNet` the hidden neuron is always
  `0` and the output is `z · x`. Every hypothesis of the remark holds and the indirect effect
  equals the total effect, yet `X` is a parent of `Y` (`ThreeNeuron.converse_fails`).
* **Cancellation.** In `ThreeNeuron.cancelNet` the hidden neuron is `-x` and the output is
  `x + z`. The direct and indirect effects are nonzero and cancel, so the total effect is always
  `0`, although `X` is a parent of `Y` (`ThreeNeuron.effects_cancel`). A zero total effect thus says
  nothing about the edges. This example does not break the converse: there the indirect effect
  differs from the total effect.

The readout of the outputs takes values in an additive group, as Definition 52 requires. For the
converse it must be injective; Definition 52 reads the outputs themselves, which is injective.
-/

namespace CausalAbstraction.Mediation

universe u v w

variable {V : Type u} {Val : V → Type v} [∀ X, Nonempty (Val X)] (part : V → Option MedVar)
  (L : CausalModel Val) {G : Type w} [AddCommGroup G]

/-- The output readout of Definition 52: read the output cell and apply `out`. -/
def outputReadout (out : CellVal Val part .output → G) : TotalSetting Val → G :=
  fun v ↦ out (cellPart part .output v)

/-- The hidden cell, as a set of low-level variables: the mediator of Definition 52. -/
def hiddenCell : Set V := {X | part X = some .hidden}

/-- **Remark 53, statement (1).** The hidden vector completely mediates the effect of the inputs
on the outputs: for all inputs `x, x'`, the indirect effect through the hidden cell equals the
total effect. -/
def CompletelyMediates (out : CellVal Val part .output → G) : Prop :=
  ∀ x x' : CellVal Val part .input,
    indirectEffect L (outputReadout part out) (cellSetting part .input x)
        (cellSetting part .input x') (hiddenCell part) =
      totalEffect L (outputReadout part out) (cellSetting part .input x)
        (cellSetting part .input x')

/-- **Remark 53, statement (2).** In the chain model `H`, the input variable is not a parent of
the output variable (Remark 6): there is no direct edge `X → Y`. -/
def NoDirectEdge : Prop := ¬ (chainModel part L).IsParent .input .output

/-! ## The effects in terms of the chain model -/

variable {part L}

/-- Patching the hidden cell with its value on the source input `x'` is fixing the hidden cell to
`hiddenOf x'`. -/
theorem interchange_hidden (x' : CellVal Val part .input) :
    interchangeIntervention L (fun _ ↦ cellSetting part .input x')
        (singleTarget (hiddenCell part)) =
      cellSetting part .hidden (hiddenOf part L x') := by
  classical
  funext X
  by_cases h : part X = some .hidden <;>
    simp [interchangeIntervention, singleTarget, hiddenCell, cellSetting, hiddenOf, cellPart, h]

/-- On the input `x`, `L` outputs what the chain model computes from `x` and `hiddenOf x`. -/
theorem output_of_input (hL : L.IsRecursive) (x : CellVal Val part .input) :
    cellPart part .output (L.intervene (hard (cellSetting part .input x))).solve =
      outputOf part L x (hiddenOf part L x) := by
  rw [outputOf, hiddenOf, solve_mul_of_agreesWith hL (cellSetting_agreesWith part .hidden _)]

/-- The indirect effect of Definition 52, read in the chain model. -/
theorem indirectEffect_eq (hL : L.IsRecursive) (out : CellVal Val part .output → G)
    (x x' : CellVal Val part .input) :
    indirectEffect L (outputReadout part out) (cellSetting part .input x)
        (cellSetting part .input x') (hiddenCell part) =
      out (outputOf part L x (hiddenOf part L x')) -
        out (outputOf part L x (hiddenOf part L x)) := by
  rw [indirectEffect, interchange_hidden, outputReadout, outputReadout, output_of_input hL]
  rfl

/-- The direct effect of Definition 52, read in the chain model. -/
theorem directEffect_eq (hL : L.IsRecursive) (out : CellVal Val part .output → G)
    (x x' : CellVal Val part .input) :
    directEffect L (outputReadout part out) (cellSetting part .input x)
        (cellSetting part .input x') (hiddenCell part) =
      out (outputOf part L x' (hiddenOf part L x)) -
        out (outputOf part L x (hiddenOf part L x)) := by
  rw [directEffect, interchange_hidden, outputReadout, outputReadout, output_of_input hL]
  rfl

/-- The total effect of Definition 52, read in the chain model. -/
theorem totalEffect_eq (hL : L.IsRecursive) (out : CellVal Val part .output → G)
    (x x' : CellVal Val part .input) :
    totalEffect L (outputReadout part out) (cellSetting part .input x)
        (cellSetting part .input x') =
      out (outputOf part L x' (hiddenOf part L x')) -
        out (outputOf part L x (hiddenOf part L x)) := by
  rw [totalEffect, outputReadout, outputReadout, output_of_input hL, output_of_input hL]

/-! ## The two statements of Remark 53 -/

/-- Statement (1) holds as soon as the output ignores the input whenever the hidden cell is fixed
to a value that some input produces. -/
theorem completelyMediates_of_outputs (hL : L.IsRecursive) (out : CellVal Val part .output → G)
    (h : ∀ x x', outputOf part L x (hiddenOf part L x') = outputOf part L x' (hiddenOf part L x')) :
    CompletelyMediates part L out := by
  intro x x'
  rw [indirectEffect_eq hL, totalEffect_eq hL, h]

/-- **Statement (1), unfolded.** With an injective readout, the hidden vector completely mediates
the effect exactly when, for every hidden value that some input `x'` produces, the output no
longer depends on the input. -/
theorem completelyMediates_iff (hL : L.IsRecursive) {out : CellVal Val part .output → G}
    (hout : Function.Injective out) :
    CompletelyMediates part L out ↔
      ∀ x x', outputOf part L x (hiddenOf part L x') = outputOf part L x' (hiddenOf part L x') := by
  refine ⟨fun h x x' ↦ hout ?_, completelyMediates_of_outputs hL out⟩
  have := h x x'
  rwa [indirectEffect_eq hL, totalEffect_eq hL, sub_left_inj] at this

/-- **Statement (2), unfolded.** There is no direct edge exactly when, for every value of the
hidden cell, the output does not depend on the input. -/
theorem noDirectEdge_iff :
    NoDirectEdge part L ↔ ∀ x x' z, outputOf part L x z = outputOf part L x' z := by
  constructor
  · intro h x x' z
    by_contra hne
    let v : TotalSetting (CellVal Val part) := fun
      | .input => x'
      | .hidden => z
      | .output => Classical.arbitrary _
    exact h ⟨v, x, by
      change outputOf part L (Function.update v .input x .input)
        (Function.update v .input x .hidden) ≠ outputOf part L (v .input) (v .hidden)
      rwa [Function.update_self, Function.update_of_ne (by decide)]⟩
  · rintro h ⟨v, x, hne⟩
    apply hne
    change outputOf part L (Function.update v .input x .input)
      (Function.update v .input x .hidden) = outputOf part L (v .input) (v .hidden)
    rw [Function.update_self, Function.update_of_ne (by decide)]
    exact h _ _ _

/-- **Remark 53, (2) ⟹ (1).** If the chain model has no direct edge from the inputs to the
outputs, then the hidden vector completely mediates the effect of the inputs on the outputs. -/
theorem completelyMediates_of_noDirectEdge (hL : L.IsRecursive)
    (out : CellVal Val part .output → G) (h : NoDirectEdge part L) :
    CompletelyMediates part L out :=
  completelyMediates_of_outputs hL out fun x x' ↦ noDirectEdge_iff.1 h x x' _

/-- **Remark 53, (1) ⟹ (2)**, under the added hypothesis that every value of the hidden cell is
produced by some input. Without it the implication fails (`ThreeNeuron.converse_fails`). -/
theorem noDirectEdge_of_completelyMediates (hL : L.IsRecursive) {out : CellVal Val part .output → G}
    (hout : Function.Injective out) (hreal : ∀ z, ∃ x, hiddenOf part L x = z)
    (h : CompletelyMediates part L out) : NoDirectEdge part L := by
  rw [noDirectEdge_iff]
  intro x₁ x₂ z
  obtain ⟨x', rfl⟩ := hreal z
  have h' := (completelyMediates_iff hL hout).1 h
  rw [h' x₁ x', h' x₂ x']

/-- **Remark 53.** When every hidden value is produced by some input and the readout is
injective, complete mediation is equivalent to the absence of a direct edge from `X` to `Y` in the
chain model. The chain model abstracts `L` (`chainModel_isConstructiveAbstraction`). -/
theorem remark53 (hL : L.IsRecursive) {out : CellVal Val part .output → G}
    (hout : Function.Injective out) (hreal : ∀ z, ∃ x, hiddenOf part L x = z) :
    CompletelyMediates part L out ↔ NoDirectEdge part L :=
  ⟨noDirectEdge_of_completelyMediates hL hout hreal, completelyMediates_of_noDirectEdge hL out⟩

end CausalAbstraction.Mediation
