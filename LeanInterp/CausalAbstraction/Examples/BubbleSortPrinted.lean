import LeanInterp.CausalAbstraction.Examples.BubbleSortModel

/-!
# The bubble sort model as printed (Geiger et al., Section 2.7)

This file checks the mechanisms of Section 2.7 exactly as printed. We keep the counting of
`BubbleSortModel.lean`: the paper's `X^j_i` is our `x (j - 1) (i - 1)`, and likewise for `Y`
and `Z`. Translated to this counting, the paper prints, for row `r` and column `c ≥ 1`:

* `Z^{r+1}_{c+1} = [Y^{r+1}_{c+1} < X^{r+1}_{c+2}]`, or `⊥` if either value is `⊥`;
* `Y^{r+1}_{c+1}` is `X^{r+1}_{c+2}` if that comparison is true, `Y^{r+1}_c` if it is false, and
  `⊥` if it is `⊥`;
* `X^{r+2}_{c+1}` is `X^{r+1}_{c+2}` if `Z^{r+1}_{c+1}` is true, `Y^{r+1}_c` if it is false, and
  `⊥` if it is `⊥`.

For the first column the paper gives the mechanisms in words: `Z^1_1` is true when
`X^1_1 > X^1_2`, and `Y^1_1` is `X^1_1` if `Z^1_1` is true and `X^1_2` otherwise.

## Three problems

1. **The printed model is cyclic.** `Z^j_i` reads `Y^j_i`, and `Y^j_i` reads `Z^j_i`. So each is
   a parent of the other (Remark 6), and the model is not acyclic, although the paper calls it
   acyclic (`printed_not_acyclic`). Figure 5a draws `Z^j_i` reading `Y^j_{i-1}` instead, which
   suggests an index slip.
2. **The cycle stalls the computation.** On the sorted input `[1, 2, 3]`, the only way to satisfy
   the equations of `Y^1_2` and `Z^1_2` is to set both to `⊥`. Then `X^2_2` is `⊥` in every
   solution, while one pass of bubble sort puts `2` there (`printed_stalls_on_sorted_input`).
   The two directions of the comparison also disagree: the words for `Z^1_1` test "greater",
   the formula for `Z^j_i` tests "less".
3. **The recursive mechanism of Figure 5b is wrong.** The paper defines the marginalized model by
   `F_{X^j_i} = Min(x_{i+1}, Max(x_i, F_{X^j_{i-1}}))`. Since `F_{X^j_{i-1}} ≤ x_i`, the inner
   maximum is always `x_i`, so the formula only takes the minimum of two neighbours
   (`printedMarginalRow_succ`). On `[3, 1, 2]` it gives `1` at the second position, where one pass
   of bubble sort gives `2` (`printedMarginalRow_wrong`). The correct mechanism is
   `Min(x_{i+1}, Max(x_1, …, x_i))` (`bubblePass_getElem`).

Our statements about the printed model use only the mechanisms that the paper prints. They hold
for every model that has these mechanisms (`PrintedCore`), whatever the unprinted details are.
We also give one such model (`printedModel`) to show the hypothesis can be met.
-/

namespace CausalAbstraction.Examples.BubbleSort

open BVar

/-! ## The printed local operations -/

/-- The printed comparison of `Z^j_i`: true when the first value is smaller than the second. -/
def printedLess : Option ℕ → Option ℕ → Option Bool
  | some a, some b => some (decide (a < b))
  | _, _ => none

/-- The printed choice of `Y^j_i` and `X^{j+1}_i`: the next element when the comparison is true,
the other value when it is false, and `⊥` when it is `⊥`. -/
def printedPick (z : Option Bool) (next other : Option ℕ) : Option ℕ :=
  match z with
  | some true => next
  | some false => other
  | none => none

/-- **The printed mechanisms** that our results use. `M` has them when the input variables
default to `⊥`, `Z^1_1` and `Y^1_1` follow the paper's words, `Y^1_2` and `Z^1_2` follow the
printed formulas, and `X^2_2` follows the printed formula. -/
structure PrintedCore (M : CausalModel BVal) : Prop where
  /-- `Z^1_1` is true when `X^1_1 > X^1_2`, and `⊥` if either is `⊥`. -/
  z11 : ∀ v, M.mech (z 0 0) v = printedLess (v (x 0 1)) (v (x 0 0))
  /-- `Y^1_1` is `X^1_1` if `Z^1_1` is true and `X^1_2` if it is false. -/
  y11 : ∀ v, M.mech (y 0 0) v = printedPick (v (z 0 0)) (v (x 0 0)) (v (x 0 1))
  /-- `Z^1_2 = [Y^1_2 < X^1_3]`, as printed. -/
  z12 : ∀ v, M.mech (z 0 1) v = printedLess (v (y 0 1)) (v (x 0 2))
  /-- `Y^1_2` is `X^1_3` if `Z^1_2` is true and `Y^1_1` if it is false, as printed. -/
  y12 : ∀ v, M.mech (y 0 1) v = printedPick (v (z 0 1)) (v (x 0 2)) (v (y 0 0))
  /-- `X^2_2` is `X^1_3` if `Z^1_2` is true and `Y^1_1` if it is false, as printed. -/
  x22 : ∀ v, M.mech (x 1 1) v = printedPick (v (z 0 1)) (v (x 0 2)) (v (y 0 0))

/-- The value carried into column `c` of row `r` in the printed model. The paper's formula for
`X^{j+1}_1` reads `Y^j_0`, which does not exist; we read `X^j_1` instead. Nothing below depends on
this choice. -/
def printedCarried (v : TotalSetting BVal) (r : ℕ) : ℕ → Option ℕ
  | 0 => v (x r 0)
  | c + 1 => v (y r c)

/-- **One model with the printed mechanisms.** Where the paper is silent (the first column of
rows after the first), we copy the first row's rule. -/
def printedModel : CausalModel BVal :=
  ⟨fun
    | x 0 _ => fun _ ↦ none
    | x (r + 1) c => fun v ↦ printedPick (v (z r c)) (v (x r (c + 1))) (printedCarried v r c)
    | z r 0 => fun v ↦ printedLess (v (x r 1)) (v (x r 0))
    | y r 0 => fun v ↦ printedPick (v (z r 0)) (v (x r 0)) (v (x r 1))
    | z r (c + 1) => fun v ↦ printedLess (v (y r (c + 1))) (v (x r (c + 2)))
    | y r (c + 1) => fun v ↦ printedPick (v (z r (c + 1))) (v (x r (c + 2))) (v (y r c))⟩

/-- The model `printedModel` has the printed mechanisms. -/
theorem printedModel_core : PrintedCore printedModel :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ## The printed model is cyclic -/

/-- A total setting with chosen values for `X^1_3`, `Y^1_2` and `Z^1_2`, and `⊥` elsewhere. -/
def probe (x13 y12 : Option ℕ) (z12 : Option Bool) : TotalSetting BVal
  | x 0 2 => x13
  | y 0 1 => y12
  | z 0 1 => z12
  | x _ _ => none
  | y _ _ => none
  | z _ _ => none

/-- With the printed mechanisms, `Y^1_2` is a parent of `Z^1_2`: changing `Y^1_2` from `5` to `1`
flips the comparison with `X^1_3 = 3`. -/
theorem printed_y12_parent_z12 {M : CausalModel BVal} (hM : PrintedCore M) :
    M.IsParent (y 0 1) (z 0 1) := by
  refine ⟨probe (some 3) (some 5) none, some 1, ?_⟩
  rw [hM.z12, hM.z12]
  decide

/-- With the printed mechanisms, `Z^1_2` is a parent of `Y^1_2`: changing the comparison from
true to false switches `Y^1_2` from `X^1_3 = 3` to `Y^1_1 = ⊥`. -/
theorem printed_z12_parent_y12 {M : CausalModel BVal} (hM : PrintedCore M) :
    M.IsParent (z 0 1) (y 0 1) := by
  refine ⟨probe (some 3) none (some true), some false, ?_⟩
  rw [hM.y12, hM.y12]
  decide

/-- **The printed model is not acyclic.** `Y^1_2` and `Z^1_2` are parents of each other, so
`Y^1_2` is its own ancestor. This holds for every model with the printed mechanisms. -/
theorem printed_not_acyclic {M : CausalModel BVal} (hM : PrintedCore M) : ¬ M.IsAcyclic :=
  fun hacyc ↦ hacyc (y 0 1) (.tail (.single (printed_y12_parent_z12 hM))
    (printed_z12_parent_y12 hM))

/-! ## The cycle stalls on a sorted input -/

/-- On the input `[1, 2, 3]`, with `Y^1_1 = 2` and `X^1_3 = 3`, the printed equations of `Y^1_2`
and `Z^1_2` have only the blank solution: a true comparison forces `Y^1_2 = 3`, which makes the
comparison false, and a false comparison forces `Y^1_2 = 2`, which makes it true. -/
theorem printed_cycle_blank (y12 : Option ℕ) (z12 : Option Bool)
    (hz : z12 = printedLess y12 (some 3)) (hy : y12 = printedPick z12 (some 3) (some 2)) :
    y12 = none ∧ z12 = none := by
  rcases z12 with _ | _ | _
  · simpa [printedPick] using hy
  · simp only [printedPick] at hy
    subst hy
    simp [printedLess] at hz
  · simp only [printedPick] at hy
    subst hy
    simp [printedLess] at hz

/-- **The printed model stalls on the sorted input `[1, 2, 3]`.** In every solution of a model with
the printed mechanisms under this input, `Y^1_2` and `Z^1_2` are `⊥`, and so is `X^2_2`. One pass
of bubble sort leaves `2` in that position, and so does the corrected model of
`BubbleSortModel.lean`. -/
theorem printed_stalls_on_sorted_input {M : CausalModel BVal} (hM : PrintedCore M)
    {v : TotalSetting BVal}
    (hv : v ∈ (M.intervene (hard (inputIntervention [1, 2, 3]))).solutions) :
    v (y 0 1) = none ∧ v (z 0 1) = none ∧ v (x 1 1) = none := by
  have hsol := (mem_solutions_hard M _ v).1 hv
  have hfix : ∀ c (h : c < 3), v (x 0 c) = some ([1, 2, 3] : List ℕ)[c] := fun c h ↦
    hsol.1 (x 0 c) _ (by simp [inputIntervention, h])
  have h11 : v (z 0 0) = some false := by
    rw [hsol.2 _ rfl, hM.z11, hfix 1 (by decide), hfix 0 (by decide)]
    rfl
  have hy11 : v (y 0 0) = some 2 := by
    rw [hsol.2 _ rfl, hM.y11, h11, hfix 1 (by decide)]
    rfl
  have hz : v (z 0 1) = printedLess (v (y 0 1)) (some 3) := by
    rw [hsol.2 _ rfl, hM.z12, hfix 2 (by decide)]
    rfl
  have hy : v (y 0 1) = printedPick (v (z 0 1)) (some 3) (some 2) := by
    rw [hsol.2 _ rfl, hM.y12, hfix 2 (by decide), hy11]
    rfl
  obtain ⟨hy12, hz12⟩ := printed_cycle_blank _ _ hz hy
  refine ⟨hy12, hz12, ?_⟩
  rw [hsol.2 _ rfl, hM.x22, hz12]
  rfl

/-- The corrected model puts `2` where the printed model stalls. -/
example : run [1, 2, 3] (x 1 1) = some 2 := by
  rw [solve_input_row]
  decide

/-! ## The recursive mechanism of Figure 5b -/

/-- **The printed recursive mechanism of Figure 5b**, on a row `s` without blanks:
`X_0 = Min(x_0, x_1)` and `X_{i+1} = Min(x_{i+2}, Max(x_{i+1}, X_i))` (counting from `0`). -/
def printedMarginalRow (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => min (s 0) (s 1)
  | i + 1 => min (s (i + 2)) (max (s (i + 1)) (printedMarginalRow s i))

/-- Each printed entry is at most the next input entry. -/
theorem printedMarginalRow_le (s : ℕ → ℕ) (i : ℕ) : printedMarginalRow s i ≤ s (i + 1) := by
  cases i with
  | zero => exact min_le_right _ _
  | succ i => exact min_le_left _ _

/-- **The printed recursion only compares neighbours.** Since the previous entry is at most
`x_{i+1}`, the inner maximum is `x_{i+1}`, and the formula reduces to the minimum of two
neighbouring inputs. The carried maximum of bubble sort is lost. -/
theorem printedMarginalRow_succ (s : ℕ → ℕ) (i : ℕ) :
    printedMarginalRow s (i + 1) = min (s (i + 2)) (s (i + 1)) := by
  rw [printedMarginalRow, max_eq_left (printedMarginalRow_le s i)]

/-- **The printed recursion is not one pass of bubble sort.** On `[3, 1, 2]` it gives `1` at the
second position, while one pass of bubble sort, the corrected formula `bubblePass_getElem`, and
the corrected causal model all give `2`. -/
theorem printedMarginalRow_wrong :
    printedMarginalRow (([3, 1, 2] : List ℕ).getD · 0) 1 = 1 ∧
      (bubblePass [3, 1, 2])[1]? = some 2 ∧ run [3, 1, 2] (x 1 1) = some 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [solve_input_row]
  decide

end CausalAbstraction.Examples.BubbleSort
