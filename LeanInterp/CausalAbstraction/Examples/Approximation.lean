import LeanInterp.CausalAbstraction.Approximate

/-!
# Example 5: approximating a sum by a sum of last digits (Geiger et al., Section 2.4)

The low-level model `M` adds two natural numbers `X₁` and `X₂` into `Y`. The high-level model
adds them too, but the map `τ` keeps only the last digit of each variable:
`τ(x₁, x₂, y) = (x₁ % 10, x₂ % 10, y % 10)`, and `ω` sends the input intervention `(x₁, x₂)` to
`(x₁ % 10, x₂ % 10)`. The similarity is the absolute difference of the outputs and the statistic is
the expected value.

On a pair of digits `(a, b)`, the translated low-level output is `(a + b) % 10` and the high-level
output is `a + b`. They differ by `10` exactly when the sum carries, which happens for `45` of the
`100` pairs. So the score is `4.5` (`example5_score`).

The paper says that the high-level variables take values `{0, 10, 20, …}`, but its own `τ` and its
computation use last digits `{0, …, 9}` for the inputs. We follow the computation. The paper's
distribution is "uniform over hard interventions on `X₁` and `X₂`"; since there are infinitely many,
we read it as uniform over pairs of digits, which is the reading that gives `4.5`.
-/

namespace CausalAbstraction.Examples.Example5

/-- The variables: two addends and their sum. -/
inductive Var
  | x1
  | x2
  | y
  deriving DecidableEq

open Var

/-- Every variable holds a natural number. -/
abbrev Val : Var → Type := fun _ ↦ ℕ

/-- **The adder.** Addends default to `0` and `Y = X₁ + X₂`. Both `M` and `M*` are this model. -/
def adder : CausalModel Val :=
  ⟨fun
    | x1 | x2 => fun _ ↦ 0
    | y => fun v ↦ v x1 + v x2⟩

/-- The input intervention `X₁ := a, X₂ := b`. -/
def inputs (a b : ℕ) : PartialSetting Val := .single x1 a * .single x2 b

/-- The setting `(a, b, c)`. -/
def setting (a b c : ℕ) : TotalSetting Val := fun
  | x1 => a
  | x2 => b
  | y => c

/-- The input intervention fixes `X₁` to `a`. -/
theorem inputs_x1 (a b : ℕ) : inputs a b x1 = some a := by
  simp [inputs, PartialSetting.mul_apply]

/-- The input intervention fixes `X₂` to `b`. -/
theorem inputs_x2 (a b : ℕ) : inputs a b x2 = some b := by
  simp [inputs, PartialSetting.mul_apply]

/-- The input intervention leaves `Y` unfixed. -/
theorem inputs_y (a b : ℕ) : inputs a b y = none := by
  simp [inputs, PartialSetting.mul_apply]

/-- On the input `(a, b)` the adder has the single solution `(a, b, a + b)`. -/
theorem mem_solutions_inputs (a b : ℕ) (w : TotalSetting Val) :
    w ∈ (adder.intervene (hard (inputs a b))).solutions ↔ w = setting a b (a + b) := by
  rw [mem_solutions_hard]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : w x1 = a := h1 x1 a (inputs_x1 a b)
    have hb : w x2 = b := h1 x2 b (inputs_x2 a b)
    have hy : w y = w x1 + w x2 := h2 y (inputs_y a b)
    funext X
    cases X
    · exact ha
    · exact hb
    · change w y = a + b
      rw [hy, ha, hb]
  · rintro rfl
    refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
    · cases X
      · rw [inputs_x1] at hX; exact Option.some.inj hX
      · rw [inputs_x2] at hX; exact Option.some.inj hX
      · rw [inputs_y] at hX; cases hX
    · cases X
      · rw [inputs_x1] at hX; cases hX
      · rw [inputs_x2] at hX; cases hX
      · rfl

/-- On the input `(a, b)`, `Solve` of the adder is `(a, b, a + b)`. -/
theorem solve_inputs (a b : ℕ) :
    (adder.intervene (hard (inputs a b))).solve = setting a b (a + b) :=
  CausalModel.solve_eq _
    ⟨_, (mem_solutions_inputs a b _).2 rfl, fun w hw ↦ (mem_solutions_inputs a b w).1 hw⟩
    ((mem_solutions_inputs a b _).2 rfl)

/-- The map `τ`: keep the last digit of every variable. -/
def lastDigits (v : TotalSetting Val) : Option (TotalSetting Val) :=
  some fun X ↦ v X % 10

/-- The similarity: the absolute difference of the outputs. -/
noncomputable def outputGap (a : Option (TotalSetting Val)) (b : TotalSetting Val) : ℝ :=
  (a.map fun a ↦ |(a y : ℝ) - (b y : ℝ)|).getD 0

/-- The intervention names: pairs of digits. -/
abbrev Digits := Fin 10 × Fin 10

/-- The uniform distribution over pairs of digits. -/
noncomputable def P : PMF Digits := uniformPMF Finset.univ Finset.univ_nonempty

/-- The low-level intervention for a pair of digits. -/
def low (d : Digits) : Interventional Val := hard (inputs d.1 d.2)

/-- `ω` of the low-level intervention: the last digits of the inputs, which are the digits
themselves. -/
def high (d : Digits) : Interventional Val := hard (inputs (d.1 % 10) (d.2 % 10))

/-- On a pair of digits, the gap between the translated low-level output and the high-level output
is the amount lost to the carry. -/
theorem gap_eq (d : Digits) :
    outputGap (lastDigits (adder.intervene (low d)).solve) (adder.intervene (high d)).solve =
      ((d.1.val + d.2.val - (d.1.val + d.2.val) % 10 : ℕ) : ℝ) := by
  obtain ⟨a, b⟩ := d
  have ha : (a : ℕ) % 10 = a := Nat.mod_eq_of_lt a.isLt
  have hb : (b : ℕ) % 10 = b := Nat.mod_eq_of_lt b.isLt
  simp only [low, high, ha, hb, solve_inputs, lastDigits, outputGap, Option.map_some,
    Option.getD_some, setting]
  generalize (a : ℕ) + (b : ℕ) = n
  have hle : ((n % 10 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.mod_le n 10)
  rw [abs_sub_comm, Nat.cast_sub (Nat.mod_le n 10), abs_of_nonneg (sub_nonneg.2 hle)]

/-- The total gap over all `100` pairs of digits is `450`: the `45` carrying pairs contribute
`10` each. -/
theorem sum_gaps : ∑ d : Digits, (d.1.val + d.2.val - (d.1.val + d.2.val) % 10) = 450 := by
  decide

/-- **Example 5.** The approximation score of the last-digit adder is `4.5`. -/
theorem example5_score :
    approximationScore expectation P outputGap lastDigits adder adder low high = 9 / 2 := by
  unfold approximationScore P
  rw [expectation_uniformPMF]
  simp only [gap_eq]
  rw [← Nat.cast_sum, sum_gaps]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

end CausalAbstraction.Examples.Example5
