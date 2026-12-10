import LeanInterp.CausalAbstraction.Methods.MediationRemark

/-!
# Three-neuron examples for Remark 53 (Geiger et al., Section 3.4.1)

A network with one input neuron, one hidden neuron and one output neuron, all real-valued:
the input defaults to `0`, the hidden neuron computes `g(x)` and the output computes `f(x, z)`.
Every hypothesis of Remark 53 and of the abstraction theorem holds for every `g` and `f`
(`hypotheses`). Three choices show what Remark 53 can and cannot say.

* `chainNet` (`z = x`, `y = z`): a true chain. There is no direct edge, the hidden vector
  completely mediates, and every hidden value is produced by an input (`chainNet_remark53`).
* `deadNet` (`z = 0`, `y = z · x`): the hidden neuron is dead. The indirect effect equals the
  total effect for all inputs, yet the input is a parent of the output in the chain model, because
  the edge only acts at hidden values that no input produces (`converse_fails`).
* `cancelNet` (`z = -x`, `y = x + z`): the direct and indirect effects cancel. The total effect is
  always `0`, yet the input is a parent of the output (`effects_cancel`).
-/

namespace CausalAbstraction.Mediation.ThreeNeuron

/-- The three neurons. -/
inductive Neuron
  | inp
  | hid
  | outp
  deriving DecidableEq

open Neuron

/-- The cells of Remark 53: the input neuron, the hidden neuron and the output neuron. -/
def part : Neuron → Option MedVar
  | inp => some .input
  | hid => some .hidden
  | outp => some .output

/-- The neuron that makes up each cell. -/
def rep : MedVar → Neuron
  | .input => inp
  | .hidden => hid
  | .output => outp

/-- The representative neuron lies in its cell. -/
theorem part_rep (c : MedVar) : part (rep c) = some c := by cases c <;> rfl

/-- A neuron lies in the cell of `c` exactly when it is the representative of `c`. -/
theorem part_eq_some_iff (X : Neuron) (c : MedVar) : part X = some c ↔ X = rep c := by
  cases X <;> cases c <;> decide

/-- The real-valued signature of the network. -/
abbrev NVal : Neuron → Type := fun _ ↦ ℝ

/-- The cell value whose single neuron holds `r`. -/
def cellOf (c : MedVar) (r : ℝ) : CellVal NVal part c := fun _ ↦ r

/-- Read the single neuron of a cell. -/
def read {c : MedVar} (a : CellVal NVal part c) : ℝ := a ⟨rep c, part_rep c⟩

/-- Reading the cell value `cellOf c r` gives `r`. -/
@[simp] theorem read_cellOf (c : MedVar) (r : ℝ) : read (cellOf c r) = r := rfl

/-- A cell value is determined by the value of its single neuron. -/
theorem cell_ext {c : MedVar} {a b : CellVal NVal part c} (h : read a = read b) : a = b := by
  funext ⟨X, hX⟩
  obtain rfl := (part_eq_some_iff X c).1 hX
  exact h

/-- **The three-neuron network.** The input defaults to `0`, the hidden neuron computes `g(x)` and
the output neuron computes `f(x, z)`. -/
def net (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : CausalModel NVal :=
  ⟨fun
    | inp => fun _ ↦ 0
    | hid => fun v ↦ g (v inp)
    | outp => fun v ↦ f (v inp) (v hid)⟩

/-- The run of the network under the hard intervention `i`, layer by layer. -/
def run (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (i : PartialSetting NVal) : TotalSetting NVal :=
  let a := (i inp).getD 0
  let b := (i hid).getD (g a)
  let c := (i outp).getD (f a b)
  fun
    | inp => a | hid => b | outp => c

/-- The layer of each neuron. -/
def Neuron.layer : Neuron → ℕ
  | inp => 0
  | hid => 1
  | outp => 2

/-- The network is recursive: each neuron reads only earlier layers. -/
theorem net_isRecursive (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : (net g f).IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure Neuron.layer).wf, ?_⟩
  intro X v w h
  cases X
  · rfl
  · change g (v inp) = g (w inp)
    rw [h inp (by decide)]
  · change f (v inp) (v hid) = f (w inp) (w hid)
    rw [h inp (by decide), h hid (by decide)]

/-- The layer-by-layer run solves the network. -/
theorem run_mem (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (i : PartialSetting NVal) :
    run g f i ∈ ((net g f).intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [run, hX, net]

/-- Every hard intervention gives the network exactly the layer-by-layer run. -/
theorem solve_net (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (i : PartialSetting NVal) :
    ((net g f).intervene (hard i)).solve = run g f i :=
  CausalModel.solve_eq _ ((net_isRecursive g f).hard i).existsUnique_solution (run_mem g f i)

/-- **Sanity check: every hypothesis holds.** For every `g` and `f` the network is recursive, its
input has a constant mechanism, no other neuron reads the output, and every cell is non-empty. -/
theorem hypotheses (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    (net g f).IsRecursive ∧ InputsConstant part (net g f) ∧ OutputsUnread part (net g f) ∧
      CellsNonempty part := by
  refine ⟨net_isRecursive g f, ?_, ?_, fun c ↦ ⟨rep c, part_rep c⟩⟩
  · intro X hX v w
    obtain rfl := (part_eq_some_iff X _).1 hX
    rfl
  · intro X hX v w h
    cases X
    · rfl
    · change g (v inp) = g (w inp)
      rw [h inp (by decide)]
    · exact absurd rfl hX

/-- **Sanity check for the abstraction theorem.** For every `g` and `f`, the chain model is a
constructive abstraction of the network (`chainModel_isConstructiveAbstraction`). -/
theorem net_abstraction (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    IsConstructiveAbstraction (net g f) (chainModel part (net g f))
      (chainAlignment part (hypotheses g f).2.2.2) :=
  let h := hypotheses g f
  chainModel_isConstructiveAbstraction h.1 h.2.1 h.2.2.1

/-- The chain model of the network: the hidden vector on the input `x` is `g(x)`. -/
theorem read_hiddenOf (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : CellVal NVal part .input) :
    read (hiddenOf part (net g f) x) = g (read x) := by
  simp [read, hiddenOf, cellPart, solve_net, run, cellSetting, rep, part]

/-- The chain model of the network: the output on input `x` and hidden value `z` is `f(x, z)`. -/
theorem read_outputOf (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : CellVal NVal part .input)
    (z : CellVal NVal part .hidden) :
    read (outputOf part (net g f) x z) = f (read x) (read z) := by
  simp [read, outputOf, cellPart, solve_net, run, cellSetting, rep, part, PartialSetting.mul_apply]

/-- The readout of the output neuron, injective on output cells. -/
theorem read_injective : Function.Injective (read : CellVal NVal part .output → ℝ) :=
  fun _ _ h ↦ cell_ext h

/-! ## A true chain -/

/-- The chain `z = x`, `y = z`. -/
def chainNet : CausalModel NVal := net id fun _ z ↦ z

/-- **Sanity check for Remark 53.** In the true chain every hidden value is produced by some
input, there is no direct edge, and the hidden vector completely mediates the effect. -/
theorem chainNet_remark53 :
    (∀ z, ∃ x, hiddenOf part chainNet x = z) ∧ NoDirectEdge part chainNet ∧
      CompletelyMediates part chainNet read := by
  have hreal : ∀ z, ∃ x, hiddenOf part chainNet x = z := fun z ↦
    ⟨cellOf .input (read z), cell_ext (by rw [chainNet, read_hiddenOf]; rfl)⟩
  have hedge : NoDirectEdge part chainNet := noDirectEdge_iff.2 fun x x' z ↦
    cell_ext (by rw [chainNet, read_outputOf, read_outputOf])
  exact ⟨hreal, hedge, (remark53 (net_isRecursive _ _) read_injective hreal).2 hedge⟩

/-! ## The converse fails: a dead hidden neuron -/

/-- The network `z = 0`, `y = z · x`: the hidden neuron is dead. -/
def deadNet : CausalModel NVal := net (fun _ ↦ 0) fun x z ↦ z * x

/-- **The converse of Remark 53 fails.** The dead-neuron network meets every hypothesis of the
remark, and the hidden vector completely mediates the effect of the input. Yet the input is a
parent of the output in the chain model: with the hidden neuron fixed to `1`, the output is `x`.
No input produces the hidden value `1`, so the effects never see this edge. -/
theorem converse_fails :
    CompletelyMediates part deadNet read ∧ ¬ NoDirectEdge part deadNet ∧
      ¬ ∃ x, hiddenOf part deadNet x = cellOf .hidden 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine completelyMediates_of_outputs (net_isRecursive _ _) read fun x x' ↦ cell_ext ?_
    rw [read_outputOf, read_outputOf, read_hiddenOf, zero_mul, zero_mul]
  · rw [noDirectEdge_iff]
    intro h
    have := congrArg read (h (cellOf .input 0) (cellOf .input 1) (cellOf .hidden 1))
    rw [deadNet, read_outputOf, read_outputOf] at this
    simp [read, cellOf] at this
  · rintro ⟨x, hx⟩
    have := congrArg read hx
    rw [deadNet, read_hiddenOf] at this
    simp [read, cellOf] at this

/-! ## Cancellation -/

/-- The network `z = -x`, `y = x + z`: the direct path and the path through `z` cancel. -/
def cancelNet : CausalModel NVal := net (fun x ↦ -x) fun x z ↦ x + z

/-- **Cancellation.** In `cancelNet` the input is a parent of the output, the direct effect is
`x' - x` and the indirect effect is `x - x'`. They cancel, so the total effect is `0` for every
pair of inputs. A zero total effect therefore does not rule out the edges `X → Y` and `X → Z`. -/
theorem effects_cancel :
    ¬ NoDirectEdge part cancelNet ∧
      ∀ x x' : CellVal NVal part .input,
        totalEffect cancelNet (outputReadout part read) (cellSetting part .input x)
            (cellSetting part .input x') = 0 ∧
        directEffect cancelNet (outputReadout part read) (cellSetting part .input x)
            (cellSetting part .input x') (hiddenCell part) = read x' - read x ∧
        indirectEffect cancelNet (outputReadout part read) (cellSetting part .input x)
            (cellSetting part .input x') (hiddenCell part) = read x - read x' := by
  have hL := net_isRecursive (fun x ↦ -x) fun x z ↦ x + z
  refine ⟨?_, fun x x' ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [noDirectEdge_iff]
    intro h
    have := congrArg read (h (cellOf .input 0) (cellOf .input 1) (cellOf .hidden 0))
    rw [cancelNet, read_outputOf, read_outputOf] at this
    simp [read, cellOf] at this
  · rw [cancelNet, totalEffect_eq hL, read_outputOf, read_outputOf, read_hiddenOf, read_hiddenOf]
    ring
  · rw [cancelNet, directEffect_eq hL, read_outputOf, read_outputOf, read_hiddenOf]
    ring
  · rw [cancelNet, indirectEffect_eq hL, read_outputOf, read_outputOf, read_hiddenOf,
      read_hiddenOf]
    ring

end CausalAbstraction.Mediation.ThreeNeuron
