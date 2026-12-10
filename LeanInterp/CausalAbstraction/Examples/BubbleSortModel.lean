import LeanInterp.CausalAbstraction.Recursive
import LeanInterp.CausalAbstraction.Examples.BubbleSort

/-!
# A causal model for bubble sort (Geiger et al., Section 2.7, Figure 5a)

Section 2.7 shows that causal models can have infinitely many variables. It builds a model `M`
that runs bubble sort on lists of any length, for any number of passes. The variables come in
rows. Row `j` holds the list after `j - 1` passes in the variables `X^j_1, X^j_2, …`. Between two
rows, the variables `Z^j_i` compare two values and the variables `Y^j_i` carry the larger value
along the row. Every variable can take the blank value `⊥`, which marks an unused position.

The printed mechanisms have index slips (see `BubbleSortPrinted.lean`). This file formalizes the
model the paper describes in words, with one consistent reading. We count rows and columns
from `0`, so the paper's `X^j_i` is our `x (j - 1) (i - 1)`.

* The **carried value** at column `c` of row `r` is `x r 0` when `c = 0`, and `y r (c - 1)`
  otherwise.
* `z r c` compares the carried value with the next element `x r (c + 1)`. It is `true` when the
  carried value is larger, as the paper's prose says for `Z^1_1`, and `⊥` if either is `⊥`.
* `y r c` carries the larger of the two on, and is `⊥` when `z r c` is `⊥`.
* `x (r + 1) c` keeps the smaller of the two. When the next element is `⊥`, the pass has reached
  the end of the list, and `x (r + 1) c` receives the carried value.
* The input variables `x 0 c` have the constant mechanism `⊥`.

## What we prove

The model has infinitely many variables, so Definition 8 does not apply directly
(`acyclic_infinite_two_solutions` shows that acyclicity alone is not enough). The model is
nevertheless **recursive**: a well-founded rank orders every computation (`model_isRecursive`).
So every hard intervention gives exactly one solution. Under the input intervention for a list
`l`, row `r` of the solution is `l` after `r` passes of bubble sort (`solve_input_row`). Each row
is one pass of the previous row (`solve_input_row_succ`). From row `l.length` on, every row is the
sorted list (`solve_input_row_sorted`), so each column is eventually constant with the sorted
entry as its limit.

## Main declarations

* `BVar`, `BVal`, `model`: the corrected model of Figure 5a.
* `model_isRecursive`, `model_existsUnique_solution`: one solution for every hard intervention.
* `inputIntervention`: the input intervention for a list.
* `row_of_solution`: in any solution with no intervention on `Y` or `Z`, each row is one pass of
  the row before.
* `solve_input_row`, `solve_input_row_succ`, `solve_input_row_sorted`.
-/

namespace CausalAbstraction.Examples.BubbleSort

/-! ## Variables and values -/

/-- The variables of the bubble sort model: list entries `x r c`, carried values `y r c` and
comparisons `z r c`, for every row `r` and column `c`. The paper writes `X^{r+1}_{c+1}`. -/
inductive BVar
  | x (row col : ℕ)
  | y (row col : ℕ)
  | z (row col : ℕ)
  deriving DecidableEq

open BVar

/-- List entries and carried values are natural numbers or the blank `⊥` (`none`). Comparisons
are truth values or `⊥`. The paper's values start at `1`; allowing `0` changes nothing. -/
abbrev BVal : BVar → Type
  | x _ _ => Option ℕ
  | y _ _ => Option ℕ
  | z _ _ => Option Bool

/-- Every variable has a value. -/
instance (X : BVar) : Nonempty (BVal X) := by cases X <;> exact ⟨none⟩

/-! ## The three local operations -/

/-- The comparison stored in `Z`: `true` when the carried value is larger than the next element,
`false` when it is not, and `⊥` if either value is `⊥`. -/
def compareCarried : Option ℕ → Option ℕ → Option Bool
  | some c, some n => some (decide (n < c))
  | _, _ => none

/-- The value stored in `Y`: the larger of the carried value and the next element. -/
def carryLarger (carried : Option ℕ) (z : Option Bool) (next : Option ℕ) : Option ℕ :=
  match z with
  | some true => carried
  | some false => next
  | none => none

/-- The value left behind in the next row: the smaller of the carried value and the next element.
At the end of the list (`z = ⊥`) it is the carried value itself. -/
def leaveSmaller (carried : Option ℕ) (z : Option Bool) (next : Option ℕ) : Option ℕ :=
  match z with
  | some true => next
  | some false => carried
  | none => carried

/-! ## The model -/

/-- The value carried into column `c` of row `r`: the first entry of the row at column `0`, and
the value stored in `y r (c - 1)` afterwards. -/
def carried (v : TotalSetting BVal) (r : ℕ) : ℕ → Option ℕ
  | 0 => v (x r 0)
  | c + 1 => v (y r c)

/-- **The bubble sort model** (Figure 5a, with one consistent reading of the printed
mechanisms). Inputs are `⊥` by default. `z r c` compares, `y r c` carries the larger value, and
`x (r + 1) c` keeps the smaller one. -/
def model : CausalModel BVal :=
  ⟨fun
    | x 0 _ => fun _ ↦ none
    | x (r + 1) c => fun v ↦ leaveSmaller (carried v r c) (v (z r c)) (v (x r (c + 1)))
    | z r c => fun v ↦ compareCarried (carried v r c) (v (x r (c + 1)))
    | y r c => fun v ↦ carryLarger (carried v r c) (v (z r c)) (v (x r (c + 1)))⟩

/-! ## The model is recursive -/

/-- A rank that every mechanism respects: each mechanism reads only variables of smaller rank.
Row `r` and column `c` sit at height `2 r + c`, and the comparison and carried value of a column
come after the next entry they read. -/
def BVar.rank : BVar → ℕ
  | x r c => 4 * (2 * r + c)
  | z r c => 4 * (2 * r + c + 1) + 1
  | y r c => 4 * (2 * r + c + 1) + 2

/-- The carried value reads only variables of rank below `4 * (2 r + c) + 3`. -/
theorem carried_congr {v w : TotalSetting BVal} {r c : ℕ}
    (h : ∀ Y : BVar, Y.rank < 4 * (2 * r + c) + 3 → v Y = w Y) :
    carried v r c = carried w r c := by
  cases c with
  | zero => exact h _ (by simp only [BVar.rank]; omega)
  | succ c => exact h _ (by simp only [BVar.rank]; omega)

/-- **The bubble sort model is recursive.** Its variables are infinite in number, but the rank
`BVar.rank` is well founded and every mechanism reads only variables of smaller rank. -/
theorem model_isRecursive : model.IsRecursive := by
  refine ⟨fun A B ↦ A.rank < B.rank, (measure BVar.rank).wf, ?_⟩
  intro X v w h
  have hc : ∀ r c, 4 * (2 * r + c) + 3 < X.rank → carried v r c = carried w r c :=
    fun r c hrc ↦ carried_congr fun Y hY ↦ h Y (by omega)
  cases X with
  | x r c =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [model]
      rw [hc r c (by simp only [BVar.rank]; omega), h (z r c) (by simp only [BVar.rank]; omega),
        h (x r (c + 1)) (by simp only [BVar.rank]; omega)]
  | z r c =>
    simp only [model]
    rw [hc r c (by simp only [BVar.rank]; omega), h (x r (c + 1)) (by simp only [BVar.rank]; omega)]
  | y r c =>
    simp only [model]
    rw [hc r c (by simp only [BVar.rank]; omega), h (z r c) (by simp only [BVar.rank]; omega),
      h (x r (c + 1)) (by simp only [BVar.rank]; omega)]

/-- **Every hard intervention gives the bubble sort model exactly one solution**, although the
model has infinitely many variables. -/
theorem model_existsUnique_solution (i : PartialSetting BVal) :
    ∃! v, v ∈ (model.intervene (hard i)).solutions :=
  (model_isRecursive.hard i).existsUnique_solution

/-! ## Passes on sequences with blanks -/

/-- The values carried along a row `s` with blanks: `s 0` at column `0`, then the larger of the
carried value and the next element. -/
def carrySeq (s : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => s 0
  | c + 1 => carryLarger (carrySeq s c) (compareCarried (carrySeq s c) (s (c + 1))) (s (c + 1))

/-- One pass over a row `s` with blanks: column `c` keeps the smaller of the carried value and
the next element. -/
def passSeq (s : ℕ → Option ℕ) (c : ℕ) : Option ℕ :=
  leaveSmaller (carrySeq s c) (compareCarried (carrySeq s c) (s (c + 1))) (s (c + 1))

/-- The row that a pass sees after its first step: the carried value in front, then the rest. -/
def shiftSeq (s : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => carrySeq s 1
  | c + 1 => s (c + 2)

/-- After its first step, a pass carries on as a pass over the shifted row. -/
theorem carrySeq_succ_eq_shift (s : ℕ → Option ℕ) (c : ℕ) :
    carrySeq s (c + 1) = carrySeq (shiftSeq s) c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [carrySeq] at ih ⊢; rw [ih]; rfl

/-- Column `c + 1` of a pass is column `c` of the pass over the shifted row. -/
theorem passSeq_succ_eq_shift (s : ℕ → Option ℕ) (c : ℕ) :
    passSeq s (c + 1) = passSeq (shiftSeq s) c := by
  simp only [passSeq, carrySeq_succ_eq_shift]
  rfl

/-- A row of blanks carries only blanks. -/
theorem carrySeq_none (c : ℕ) : carrySeq (fun _ ↦ none) c = none := by
  induction c with
  | zero => rfl
  | succ c ih => simp [carrySeq, ih, carryLarger, compareCarried]

/-- A pass over a row of blanks gives a row of blanks. -/
theorem passSeq_none (c : ℕ) : passSeq (fun _ ↦ none) c = none := by
  simp [passSeq, carrySeq_none, leaveSmaller, compareCarried]

/-- A pass that carries `a` over the list `t` agrees with `passCarrying` on lists. -/
theorem passSeq_cons (a : ℕ) (t : List ℕ) (c : ℕ) :
    passSeq (fun k ↦ (a :: t)[k]?) c = (passCarrying a t)[c]? := by
  induction t generalizing a c with
  | nil =>
    cases c with
    | zero => rfl
    | succ c =>
      have hshift : shiftSeq (fun k ↦ ([a] : List ℕ)[k]?) = fun _ ↦ none := by
        funext k; cases k <;> rfl
      rw [passSeq_succ_eq_shift, hshift, passSeq_none]
      rfl
  | cons b t ih =>
    have hcmp : compareCarried (some a) (some b) = some (decide (b < a)) := rfl
    cases c with
    | zero =>
      change leaveSmaller (some a) (compareCarried (some a) (some b)) (some b) = some (min a b)
      rw [hcmp]
      by_cases hba : b < a
      · simp [leaveSmaller, hba, min_eq_right hba.le]
      · simp [leaveSmaller, hba, min_eq_left (not_lt.1 hba)]
    | succ c =>
      have hshift : shiftSeq (fun k ↦ (a :: b :: t)[k]?) = fun k ↦ (max a b :: t)[k]? := by
        funext k
        cases k with
        | zero =>
          change carryLarger (some a) (compareCarried (some a) (some b)) (some b) = _
          rw [hcmp]
          by_cases hba : b < a
          · simp [carryLarger, hba, max_eq_left hba.le]
          · simp [carryLarger, hba, max_eq_right (not_lt.1 hba)]
        | succ k => rfl
      rw [passSeq_succ_eq_shift, hshift, ih]
      rfl

/-- **A pass on sequences is a pass on lists.** Reading a list as a row with blanks after its
end, `passSeq` computes `bubblePass`. -/
theorem passSeq_list (l : List ℕ) : passSeq (fun k ↦ l[k]?) = fun k ↦ (bubblePass l)[k]? := by
  funext c
  cases l with
  | nil => exact passSeq_none c
  | cons a t => exact passSeq_cons a t c

/-! ## Solutions -/

/-- The entries of row `r` of a total setting. -/
def rowOf (v : TotalSetting BVal) (r : ℕ) : ℕ → Option ℕ := fun c ↦ v (x r c)

/-- A hard intervention that touches only list entries, never a carried value or a comparison. -/
def FixesOnlyEntries (i : PartialSetting BVal) : Prop :=
  ∀ r c, i (y r c) = none ∧ i (z r c) = none

/-- In a solution where `Y` and `Z` follow their mechanisms, the carried values are the values
that `carrySeq` computes from the row. -/
theorem carried_of_solution {i : PartialSetting BVal} (hi : FixesOnlyEntries i)
    {v : TotalSetting BVal} (hv : v ∈ (model.intervene (hard i)).solutions) (r c : ℕ) :
    carried v r c = carrySeq (rowOf v r) c := by
  have hsol := (mem_solutions_hard model i v).1 hv
  induction c with
  | zero => rfl
  | succ c ih =>
    have hy : v (y r c) = model.mech (y r c) v := hsol.2 (y r c) (hi r c).1
    have hz : v (z r c) = model.mech (z r c) v := hsol.2 (z r c) (hi r c).2
    change v (y r c) = _
    rw [hy]
    simp only [model]
    rw [hz]
    simp only [model]
    rw [ih]
    rfl

/-- **Each row is one pass of the row before.** In any solution of an intervention that touches
only list entries, an entry of row `r + 1` that the intervention leaves alone is the value of one
pass over row `r`. -/
theorem row_of_solution {i : PartialSetting BVal} (hi : FixesOnlyEntries i)
    {v : TotalSetting BVal} (hv : v ∈ (model.intervene (hard i)).solutions) (r c : ℕ)
    (hfree : i (x (r + 1) c) = none) :
    v (x (r + 1) c) = passSeq (rowOf v r) c := by
  have hsol := (mem_solutions_hard model i v).1 hv
  have hz : v (z r c) = model.mech (z r c) v := hsol.2 (z r c) (hi r c).2
  rw [hsol.2 _ hfree]
  simp only [model]
  rw [hz]
  simp only [model]
  rw [carried_of_solution hi hv r c]
  rfl

/-! ## Input interventions -/

/-- **The input intervention for a list `l`** (Section 2.7): fix `X^1_1, …, X^1_k` to the `k`
elements of `l` and leave every other variable alone. The remaining inputs keep their default
value `⊥`. -/
def inputIntervention (l : List ℕ) : PartialSetting BVal
  | x 0 c => if c < l.length then some l[c]? else none
  | _ => none

/-- The input intervention touches only list entries. -/
theorem inputIntervention_fixesOnlyEntries (l : List ℕ) :
    FixesOnlyEntries (inputIntervention l) :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- The solution of the bubble sort model under the input intervention for `l`. -/
noncomputable def run (l : List ℕ) : TotalSetting BVal :=
  (model.intervene (hard (inputIntervention l))).solve

/-- The run is a solution. -/
theorem run_mem (l : List ℕ) : run l ∈ (model.intervene (hard (inputIntervention l))).solutions :=
  CausalModel.solve_mem _ (model_existsUnique_solution _).exists

/-- Row `0` of the run is the input list, with blanks after its end. -/
theorem run_row_zero (l : List ℕ) : rowOf (run l) 0 = fun c ↦ l[c]? := by
  funext c
  have hsol := (mem_solutions_hard model _ _).1 (run_mem l)
  by_cases hc : c < l.length
  · exact hsol.1 (x 0 c) l[c]? (by simp [inputIntervention, hc])
  · have hfree : inputIntervention l (x 0 c) = none := by simp [inputIntervention, hc]
    rw [rowOf, hsol.2 _ hfree, List.getElem?_eq_none (not_lt.1 hc)]
    rfl

/-- **Row `r` of the run is the input after `r` passes of bubble sort.** -/
theorem solve_input_row (l : List ℕ) (r c : ℕ) : run l (x r c) = (bubblePass^[r] l)[c]? := by
  induction r generalizing c with
  | zero => exact congrFun (run_row_zero l) c
  | succ r ih =>
    have hrow : rowOf (run l) r = fun k ↦ (bubblePass^[r] l)[k]? := funext ih
    rw [row_of_solution (inputIntervention_fixesOnlyEntries l) (run_mem l) r c rfl, hrow,
      passSeq_list, Function.iterate_succ_apply']

/-- **Each row of the run is one pass of the previous row.** -/
theorem solve_input_row_succ (l : List ℕ) (r c : ℕ) :
    run l (x (r + 1) c) = (bubblePass (bubblePass^[r] l))[c]? := by
  rw [solve_input_row, Function.iterate_succ_apply']

/-- **From row `l.length` on, every row is the sorted list.** So each column of the run is
eventually constant, and its limit is the corresponding entry of the sorted list. This is the
content of the value merge of Figure 5d: the abstracted model maps an unsorted input to its sorted
version. -/
theorem solve_input_row_sorted (l : List ℕ) {r : ℕ} (hr : l.length ≤ r) (c : ℕ) :
    run l (x r c) = (l.insertionSort (· ≤ ·))[c]? := by
  rw [solve_input_row, bubblePass_iterate_eq_insertionSort l hr]

/-- Sanity check: on the input `[3, 1, 2]`, the second row of the run is `[1, 2, 3]`. -/
example : run [3, 1, 2] (x 1 0) = some 1 ∧ run [3, 1, 2] (x 1 1) = some 2 ∧
    run [3, 1, 2] (x 1 2) = some 3 ∧ run [3, 1, 2] (x 1 3) = none := by
  simp only [solve_input_row]
  decide

end CausalAbstraction.Examples.BubbleSort
