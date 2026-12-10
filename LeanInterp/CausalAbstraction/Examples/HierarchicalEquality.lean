import LeanInterp.CausalAbstraction.FullConstructiveAbstraction
import LeanInterp.CausalAbstraction.Interchange

/-!
# Worked example: hierarchical equality (Geiger et al., Section 2.6)

The **hierarchical equality** task takes two pairs of shapes. The answer is `true` when both pairs
are equal or both are unequal, and `false` otherwise. For example `(⬠, ⬠, △, □)` is labelled
`false`, and `(⬠, ⬠, △, △)` and `(⬠, □, △, □)` are labelled `true`.

## The algorithm `H`

The paper's high-level model is a tree-structured algorithm (Figure 1). Four input variables
`X₁, …, X₄` hold shapes. `Y₁` computes whether the first pair is equal, `Y₂` whether the second
pair is equal, and the output `Z` whether `Y₁` and `Y₂` agree. We define this model exactly
(`algorithm`), prove that every hard intervention gives it a unique solution, and check the two
runs of Figure 1 and the high-level interchange intervention of Figure 3.

## A low-level model `L` abstracted by `H`

The paper's low-level model is a hand-crafted neural network (Figure 2). As printed, its weight
matrices have no negative entries. `Examples/PrintedNetwork.lean` formalizes that network and
proves that it does not compute the printed closed form: the network is monotone in its inputs
and the closed form is not. The closed form itself gives the wrong label on the input
`(⬠, ⬠, ⬠, ⬠)` (`printedClosedForm_ties`). The printed network also mislabels a concrete input.
So we do not use it as the low-level model here.

Instead we build a small finite network `L` with the same abstraction structure.
* Four input neurons hold shapes, coded as `0, 1, 2`.
* Neuron `D₁` computes the difference code `N₁ - N₂ (mod 3)`, and `D₂` computes `N₃ - N₄`.
  They are aligned with `Y₁` and `Y₂` through a **value merge**: code `0` means "equal".
* A **junk** neuron computes `N₁ + N₃`. Nothing reads it and no high-level variable stands for it:
  it is **marginalized**.
* The output neuron compares whether `D₁` and `D₂` are zero.

We prove that `H` is a **constructive abstraction** of `L` under this alignment
(`algorithm_abstracts_network`): for *every* aligned hard intervention, including interventions
that set `D₁` or `D₂` to arbitrary codes, the two models agree. As a corollary, the interchange
intervention accuracy is `1` for every distribution over aligned interventions
(`network_iia_eq_one`).
-/

namespace CausalAbstraction.Examples.HierarchicalEquality

/-! ## Shapes -/

/-- The three shapes of the task. -/
inductive Shape
  | pentagon
  | square
  | triangle
  deriving DecidableEq

open Shape

/-- The set of shapes is nonempty. -/
instance : Nonempty Shape := ⟨pentagon⟩

/-! ## The tree-structured algorithm `H` (Figure 1) -/

/-- The variables of the algorithm: inputs `X₁, …, X₄`, intermediate `Y₁, Y₂`, output `Z`. -/
inductive HVar
  | x1 | x2 | x3 | x4 | y1 | y2 | z
  deriving DecidableEq

open HVar

/-- Inputs hold shapes; the other variables hold truth values. -/
abbrev HVal : HVar → Type
  | x1 | x2 | x3 | x4 => Shape
  | y1 | y2 | z => Bool

/-- Every variable of the algorithm has a value. -/
instance (X : HVar) : Nonempty (HVal X) := by cases X <;> exact inferInstance

/-- **The algorithm `H`.** Inputs default to `⬠` (they are overwritten by input interventions,
Remark 7); `Y₁ = [X₁ = X₂]`, `Y₂ = [X₃ = X₄]` and `Z = [Y₁ = Y₂]`. -/
def algorithm : CausalModel HVal :=
  ⟨fun
    | x1 | x2 | x3 | x4 => fun _ ↦ pentagon
    | y1 => fun v ↦ decide (v x1 = v x2)
    | y2 => fun v ↦ decide (v x3 = v x4)
    | z => fun v ↦ decide (v y1 = v y2)⟩

/-- The run of the algorithm under the hard intervention `i`: compute layer by layer, using the
fixed value wherever `i` fixes a variable. -/
def runAlgorithm (i : PartialSetting HVal) : TotalSetting HVal :=
  let a := (i x1).getD pentagon
  let b := (i x2).getD pentagon
  let c := (i x3).getD pentagon
  let d := (i x4).getD pentagon
  let e := (i y1).getD (decide (a = b))
  let f := (i y2).getD (decide (c = d))
  let g := (i z).getD (decide (e = f))
  fun
    | x1 => a | x2 => b | x3 => c | x4 => d | y1 => e | y2 => f | z => g

/-- The layer of each variable: inputs `0`, intermediate `1`, output `2`. -/
def HVar.layer : HVar → ℕ
  | x1 | x2 | x3 | x4 => 0
  | y1 | y2 => 1
  | z => 2

/-- The algorithm is recursive: each mechanism reads only variables of a lower layer. -/
theorem algorithm_isRecursive : algorithm.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure HVar.layer).wf, ?_⟩
  intro X v w h
  cases X <;> simp only [algorithm]
  · rw [h x1 (by decide), h x2 (by decide)]
  · rw [h x3 (by decide), h x4 (by decide)]
  · rw [h y1 (by decide), h y2 (by decide)]

/-- The layer-by-layer run solves the algorithm under any hard intervention. -/
theorem runAlgorithm_mem (i : PartialSetting HVal) :
    runAlgorithm i ∈ (algorithm.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runAlgorithm, hX, algorithm]

/-- Every hard intervention gives the algorithm exactly one solution, namely `runAlgorithm i`. -/
theorem solve_algorithm (i : PartialSetting HVal) :
    (algorithm.intervene (hard i)).solve = runAlgorithm i :=
  CausalModel.solve_eq _ (CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard i))
    (runAlgorithm_mem i)

/-- **Figure 1b.** With no intervention, the setting is `[⬠, ⬠, ⬠, ⬠, T, T, T]`. -/
theorem figure1b :
    let v := (algorithm.intervene (hard 1)).solve
    v x1 = pentagon ∧ v x2 = pentagon ∧ v x3 = pentagon ∧ v x4 = pentagon ∧
      v y1 = true ∧ v y2 = true ∧ v z = true := by
  simp only [solve_algorithm]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The intervention of Figure 1c: `X₃ := △`, `X₄ := □`, `Y₁ := false`. -/
def figure1cIntervention : PartialSetting HVal :=
  .single x3 (triangle : HVal x3) * .single x4 (square : HVal x4) * .single y1 (false : HVal y1)

/-- **Figure 1c.** Under that intervention the setting is `[⬠, ⬠, △, □, F, F, T]`. -/
theorem figure1c :
    let v := (algorithm.intervene (hard figure1cIntervention)).solve
    v x1 = pentagon ∧ v x2 = pentagon ∧ v x3 = triangle ∧ v x4 = square ∧
      v y1 = false ∧ v y2 = false ∧ v z = true := by
  simp [solve_algorithm, figure1cIntervention, runAlgorithm, PartialSetting.mul_apply,
    PartialSetting.single]

/-- The input intervention that fixes the four shapes. -/
def inputs (a b c d : Shape) : PartialSetting HVal :=
  .single x1 (a : HVal x1) * .single x2 (b : HVal x2) * .single x3 (c : HVal x3) *
    .single x4 (d : HVal x4)

/-- **Figure 3, high level.** Base input `(⬠, ⬠, △, □)` is labelled `false`. Patch `Y₂` with its
value on the source input `(□, ⬠, △, △)`, where the second pair is equal. The patched run outputs
`true`: the first pair is still equal and now the second pair counts as equal too.

This follows the paper's text. The drawing of Figure 3 shows a different run: base
`(□, ⬠, △, △)`, with `Y₁` patched from the source `(⬠, ⬠, △, □)`. That run also outputs `true`. -/
theorem figure3_high :
    let base := inputs pentagon pentagon triangle square
    let patch := interchangeIntervention algorithm
      (fun _ : Fin 1 ↦ inputs square pentagon triangle triangle)
      (fun X ↦ if X = y2 then some 0 else none)
    (algorithm.intervene (hard base)).solve z = false ∧
      (algorithm.intervene (hard (base * patch))).solve z = true := by
  simp [solve_algorithm, interchangeIntervention, inputs, runAlgorithm,
    PartialSetting.mul_apply, PartialSetting.single]

/-! ## A low-level network `L` -/

/-- The neurons of the low-level network. -/
inductive LVar
  | n1 | n2 | n3 | n4 | d1 | d2 | junk | out
  deriving DecidableEq, Fintype

open LVar

/-- Shapes are coded as `0, 1, 2`; difference codes and the junk neuron live in `ℤ/3`; the output
neuron is a truth value. -/
abbrev LVal : LVar → Type
  | n1 | n2 | n3 | n4 | d1 | d2 | junk => Fin 3
  | out => Bool

/-- Every neuron of the network has a value. -/
instance (X : LVar) : Nonempty (LVal X) := by cases X <;> exact inferInstance

/-- **The network `L`.** `D₁ = N₁ - N₂`, `D₂ = N₃ - N₄` (mod 3), a junk neuron `N₁ + N₃` that
nothing reads, and the output `[D₁ = 0] = [D₂ = 0]`. -/
def network : CausalModel LVal :=
  ⟨fun
    | n1 | n2 | n3 | n4 => fun _ ↦ (0 : Fin 3)
    | d1 => fun v ↦ (v n1 - v n2 : Fin 3)
    | d2 => fun v ↦ (v n3 - v n4 : Fin 3)
    | junk => fun v ↦ (v n1 + v n3 : Fin 3)
    | out => fun v ↦ decide ((v d1 = 0) = (v d2 = 0))⟩

/-- The run of the network under the hard intervention `i`. -/
def runNetwork (i : PartialSetting LVal) : TotalSetting LVal :=
  let a := (i n1).getD 0
  let b := (i n2).getD 0
  let c := (i n3).getD 0
  let d := (i n4).getD 0
  let e := (i d1).getD (a - b)
  let f := (i d2).getD (c - d)
  let j := (i junk).getD (a + c)
  let g := (i out).getD (decide ((e = 0) = (f = 0)))
  fun
    | n1 => a | n2 => b | n3 => c | n4 => d | d1 => e | d2 => f | junk => j | out => g

/-- The layer of each neuron. -/
def LVar.layer : LVar → ℕ
  | n1 | n2 | n3 | n4 => 0
  | d1 | d2 | junk => 1
  | out => 2

/-- The network is recursive: each mechanism reads only neurons of a lower layer. -/
theorem network_isRecursive : network.IsRecursive := by
  refine ⟨fun A B ↦ A.layer < B.layer, (measure LVar.layer).wf, ?_⟩
  intro X v w h
  cases X <;> simp only [network]
  · rw [h n1 (by decide), h n2 (by decide)]
  · rw [h n3 (by decide), h n4 (by decide)]
  · rw [h n1 (by decide), h n3 (by decide)]
  · rw [h d1 (by decide), h d2 (by decide)]

/-- The layer-by-layer run solves the network under any hard intervention. -/
theorem runNetwork_mem (i : PartialSetting LVal) :
    runNetwork i ∈ (network.intervene (hard i)).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;> cases X <;> simp [runNetwork, hX, network]

/-- Every hard intervention gives the network exactly one solution, namely `runNetwork i`. -/
theorem solve_network (i : PartialSetting LVal) :
    (network.intervene (hard i)).solve = runNetwork i :=
  CausalModel.solve_eq _ (CausalModel.existsUnique_solution _ (network_isRecursive.hard i))
    (runNetwork_mem i)

/-! ## The alignment -/

/-- Decode a shape code. -/
def decodeShape : Fin 3 → Shape
  | 0 => pentagon
  | 1 => square
  | 2 => triangle

/-- The neuron that represents each high-level variable. -/
def rep : HVar → LVar
  | x1 => n1 | x2 => n2 | x3 => n3 | x4 => n4 | y1 => d1 | y2 => d2 | z => out

/-- The cell of each neuron: inputs go to inputs, `D₁` to `Y₁`, `D₂` to `Y₂`, the output to `Z`,
and the junk neuron to the forgotten cell `⊥`. -/
def cellOf : LVar → Option HVar
  | n1 => some x1 | n2 => some x2 | n3 => some x3 | n4 => some x4
  | d1 => some y1 | d2 => some y2 | out => some z | junk => none

/-- A neuron belongs to the cell of `X_H` exactly when it is the neuron that represents `X_H`. -/
theorem cellOf_eq_some_iff (XL : LVar) (XH : HVar) : cellOf XL = some XH ↔ XL = rep XH := by
  cases XL <;> cases XH <;> decide

/-- How each high-level variable reads its neuron: decode shapes, merge difference codes into
"equal / not equal", and copy the output. -/
def readCell : (XH : HVar) → LVal (rep XH) → HVal XH
  | x1 => decodeShape | x2 => decodeShape | x3 => decodeShape | x4 => decodeShape
  | y1 => fun (e : Fin 3) ↦ decide (e = 0) | y2 => fun (e : Fin 3) ↦ decide (e = 0)
  | z => fun (b : Bool) ↦ b

/-- **The alignment** of Section 2.6, adapted to `L`. -/
def alignment : Alignment LVal HVal where
  cell := cellOf
  cell_nonempty XH := ⟨rep XH, by cases XH <;> rfl⟩
  map XH v := some (readCell XH (v (rep XH)))
  map_local XH v w h := by rw [h (rep XH) (by cases XH <;> rfl)]
  map_surjective XH x := by
    refine ⟨fun Y ↦ ?_, ?_⟩
    · -- a low-level setting whose neuron `rep XH` reads as `x`
      exact if h : Y = rep XH then h ▸
        (match XH, x with
          | x1, pentagon | x2, pentagon | x3, pentagon | x4, pentagon => (0 : Fin 3)
          | x1, square | x2, square | x3, square | x4, square => (1 : Fin 3)
          | x1, triangle | x2, triangle | x3, triangle | x4, triangle => (2 : Fin 3)
          | y1, true | y2, true => (0 : Fin 3)
          | y1, false | y2, false => (1 : Fin 3)
          | z, b => b)
        else Classical.arbitrary _
    · cases XH <;> cases x <;> rfl

/-- The high-level intervention that an aligned low-level intervention stands for: read each
fixed neuron through its cell map. -/
def liftIntervention (i : PartialSetting LVal) : PartialSetting HVal :=
  fun XH ↦ (i (rep XH)).map (readCell XH)

/-- An aligned low-level intervention stands for the high-level intervention obtained by reading
each fixed neuron through its cell map. -/
theorem interventionMap_eq (xL : PartialSetting LVal) {xH : PartialSetting HVal}
    (h : alignment.interventionMap xL = some xH) : xH = liftIntervention xL := by
  unfold Alignment.interventionMap at h
  split_ifs at h with hal
  cases h
  funext XH
  have hfix : alignment.FixesCell xL XH ↔ xL (rep XH) ≠ none := by
    constructor
    · intro hf; exact hf (rep XH) ((cellOf_eq_some_iff _ _).2 rfl)
    · intro hn XL hXL
      rw [show alignment.cell = cellOf from rfl, cellOf_eq_some_iff] at hXL
      subst hXL; exact hn
  by_cases hn : xL (rep XH) = none
  · rw [ite_eq_right (fun hf ↦ hfix.1 hf hn)]
    simp [liftIntervention, hn]
  · rw [ite_eq_left (hfix.2 hn)]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
    simp [alignment, liftIntervention, hx, PartialSetting.overwrite]

/-- Two shape codes decode to the same shape exactly when their difference is zero. -/
theorem decodeShape_eq_iff (a b : Fin 3) : decodeShape a = decodeShape b ↔ a - b = 0 := by
  revert a b; decide

/-- Reading an optional shape code with default `0` commutes with decoding. -/
theorem input_code' (a : Option (Fin 3)) :
    (a.map decodeShape).getD (decodeShape 0) = decodeShape (a.getD 0) := by
  cases a <;> rfl

/-- How `Y₁` (or `Y₂`) is computed at the two levels, for any intervention on the inputs and on
the difference neuron: the merged difference code agrees with the high-level equality test. -/
theorem equality_code (o a b : Option (Fin 3)) :
    decide (o.getD (a.getD 0 - b.getD 0) = 0) =
      (o.map fun e ↦ decide (e = 0)).getD
        (decide ((a.map decodeShape).getD pentagon = (b.map decodeShape).getD pentagon)) := by
  cases o with
  | some e => rfl
  | none =>
    simp only [Option.getD_none, Option.map_none]
    congr 1
    apply propext
    rw [show pentagon = decodeShape 0 from rfl, input_code', input_code', decodeShape_eq_iff]

/-- How the output is computed at the two levels. -/
theorem output_code (o : Option Bool) (od1 od2 a b c d : Option (Fin 3)) :
    o.getD (decide ((od1.getD (a.getD 0 - b.getD 0) = 0) = (od2.getD (c.getD 0 - d.getD 0) = 0))) =
      (o.map fun x ↦ x).getD (decide (
        (od1.map fun e ↦ decide (e = 0)).getD
          (decide ((a.map decodeShape).getD pentagon = (b.map decodeShape).getD pentagon)) =
        (od2.map fun e ↦ decide (e = 0)).getD
          (decide ((c.map decodeShape).getD pentagon = (d.map decodeShape).getD pentagon)))) := by
  rw [← equality_code, ← equality_code]
  cases o <;> simp

/-- How the inputs are read at the two levels. -/
theorem input_code (a : Option (Fin 3)) :
    decodeShape (a.getD 0) = (a.map decodeShape).getD pentagon := by
  cases a <;> rfl

/-- The low-level run, read through the alignment, is the high-level run of the lifted
intervention. -/
theorem tau_runNetwork (i : PartialSetting LVal) :
    alignment.tau (runNetwork i) = some (runAlgorithm (liftIntervention i)) := by
  rw [Alignment.tau_eq_some]
  intro XH
  simp only [alignment, Option.some.injEq]
  cases XH
  · exact input_code (i n1)
  · exact input_code (i n2)
  · exact input_code (i n3)
  · exact input_code (i n4)
  · exact equality_code (i d1) (i n1) (i n2)
  · exact equality_code (i d2) (i n3) (i n4)
  · exact output_code (i out) (i d1) (i d2) (i n1) (i n2) (i n3) (i n4)

/-- **Section 2.6, Equation (7).** The algorithm `H` is a constructive abstraction of the network
`L` under the alignment: for every aligned low-level hard intervention `x_L`,
`τ^π(Solve(L_{x_L})) = Solve(H_{ω^π(x_L)})`. -/
theorem algorithm_abstracts_network : IsConstructiveAbstraction network algorithm alignment := by
  intro xL xH h
  rw [interventionMap_eq xL h]
  rw [solutionsCorrespond_iff_of_unique
    (CausalModel.existsUnique_solution _ (network_isRecursive.hard xL))
    (CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard _)),
    solve_network, solve_algorithm]
  exact tau_runNetwork xL

/-- **Interchange intervention accuracy.** On every distribution over aligned interventions, the
network and the algorithm agree on the output: IIA is `1`. -/
theorem network_iia_eq_one {ι : Type*} (P : PMF ι) (low : ι → PartialSetting LVal)
    (haligned : ∀ i ∈ P.support, (alignment.interventionMap (low i)).isSome) :
    interchangeInterventionAccuracy network algorithm alignment {z} P low = 1 :=
  iia_eq_one_of_constructive algorithm_abstracts_network {z} P low haligned
    (fun _ ↦ CausalModel.existsUnique_solution _ (network_isRecursive.hard _))
    (fun _ ↦ CausalModel.existsUnique_solution _ (algorithm_isRecursive.hard _))

/-- Every shape code, difference code and output bit has two values. -/
instance (X : LVar) : Nontrivial (LVal X) := by cases X <;> exact inferInstance

/-- Every shape and truth value has two values. -/
instance (X : HVar) : Nontrivial (HVal X) := by
  cases X <;> first | exact inferInstance | exact ⟨⟨pentagon, square, by decide⟩⟩

/-- **Definition 33 in full.** The algorithm is a constructive abstraction of the network with
every condition of Definition 25: intervention algebras, surjective `τ^π` and `ω^π`, and a
monotone `ω^π`. The cells are finite because the network has finitely many neurons. -/
theorem algorithm_abstracts_network_full :
    IsFullConstructiveAbstraction network algorithm alignment :=
  algorithm_abstracts_network.isFull fun _ ↦ Set.toFinite _

/-! ## On the printed network of Figure 2 -/

/-- The closed form printed under Figure 2 for the first output logit (the second is `0`):
`||a − b| − |c − d|| − (1 − ε)|a − b| − (1 − ε)|c − d|`. -/
noncomputable def printedClosedForm (ε : ℝ) (a b c d : Fin 2 → ℝ) : ℝ :=
  |‖a - b‖ - ‖c - d‖| - (1 - ε) * ‖a - b‖ - (1 - ε) * ‖c - d‖

/-- **The printed closed form mislabels.** On an input whose two pairs are both equal, the
correct label is `true`, but the printed first logit is `0`, equal to the second. So `O_True` is
not larger than `O_False` and the network would answer `false`. On an input with one equal pair
and one unequal pair, the correct label is `false`, but the first logit is positive for every
`ε > 0`. -/
theorem printedClosedForm_ties (ε : ℝ) (a c : Fin 2 → ℝ) :
    printedClosedForm ε a a c c = 0 := by
  simp [printedClosedForm]

/-- The printed closed form is positive on inputs whose first pair is equal and whose second pair is
not, although the correct label is `false`. -/
theorem printedClosedForm_pos {ε : ℝ} (hε : 0 < ε) (a c d : Fin 2 → ℝ) (hcd : c ≠ d) :
    0 < printedClosedForm ε a a c d := by
  have : 0 < ‖c - d‖ := norm_pos_iff.2 (sub_ne_zero.2 hcd)
  simp only [printedClosedForm, sub_self, norm_zero, zero_sub, abs_neg, abs_norm, mul_zero]
  nlinarith

end CausalAbstraction.Examples.HierarchicalEquality
