import LeanInterp.CausalAbstraction.Intervention

/-!
# Example 1: hard interventions, soft interventions and interventionals

This file works through Example 1 of Geiger et al. (Section 2.1) in Lean.

The model has two variables. `X` takes a digit `0, …, 9` and `Y` takes a truth value. The
mechanism of `X` is the constant `0`; the mechanism of `Y` computes `X > 5`. So the graph has one
edge, from `X` to `Y`.

We compare four ways to change the model.

* The **hard intervention** `Y := true` replaces the mechanism of `Y` by a constant.
* The **soft intervention** `I` gives `Y` the new mechanism `X ≤ 5`.
* The **interventional** `𝓘` negates whatever mechanism `Y` had. Applied to this model it gives
  the same mechanisms as `I`, and applying it twice gives back the original model.
* The interventional `J` rewires both variables: `X` becomes `6` when `Y` is true and `0`
  otherwise, and `Y` is negated. This creates a cycle. The model `M_J` has no solution, while
  `M_{J ◦ J}` has exactly the two solutions `(6, true)` and `(0, false)`.
-/

namespace CausalAbstraction.Examples.Example1

/-- The two variables of Example 1. -/
inductive Var
  | X
  | Y
  deriving DecidableEq

open Var

/-- `X` takes digits and `Y` takes truth values. -/
abbrev Val : Var → Type
  | X => Fin 10
  | Y => Bool

/-- The model of Example 1: `F_X = 0` and `F_Y = (X > 5)`. -/
def model : CausalModel Val :=
  ⟨fun
    | X => fun _ ↦ (0 : Fin 10)
    | Y => fun v ↦ decide (5 < v X)⟩

/-- The hard intervention `Y := true`. -/
def setYTrue : Interventional Val := hard (.single Y (true : Bool))

/-- The soft intervention giving `Y` the mechanism `X ≤ 5`. -/
def softY : Interventional Val :=
  soft (.single (Val := fun Z ↦ TotalSetting Val → Val Z) Y fun v ↦ decide (v X ≤ 5))

/-- The interventional that negates the mechanism of `Y`, whatever it is. -/
def negateY : Interventional Val :=
  ofFamily (.single (Val := fun Z ↦ (TotalSetting Val → Val Z) → TotalSetting Val → Val Z) Y
    fun F v ↦ !(F v))

/-- The interventional `J`: `X` becomes `6 · 1[Y]` and `Y` is negated. -/
def rewire : Interventional Val :=
  ⟨fun F ↦ fun
    | X => fun v ↦ if v Y then (6 : Fin 10) else 0
    | Y => fun v ↦ !(F Y v)⟩

/-- Under `Y := true`, the mechanism of `Y` is the constant `true` and `X` is unchanged. -/
theorem setYTrue_mech (v : TotalSetting Val) :
    (model.intervene setYTrue).mech Y v = true ∧ (model.intervene setYTrue).mech X v = 0 := by
  simp [setYTrue, model, hard, CausalModel.intervene]

/-- The soft intervention and the negating interventional give the same mechanisms here. -/
theorem softY_eq_negateY : model.intervene softY = model.intervene negateY := by
  ext Z v
  cases Z with
  | X => rfl
  | Y =>
    simp only [CausalModel.intervene_mech, softY, soft, negateY, ofFamily,
      PartialSetting.single_same, Option.getD_some, Option.elim_some, model]
    generalize v X = x
    revert x
    decide

/-- Applying the soft intervention twice is the same as applying it once (left-annihilation). -/
theorem softY_twice : model.intervene (softY * softY) = model.intervene softY := by
  rw [softY, soft_mul, PartialSetting.single_mul_single_same]

/-- Negating twice gives back the original model. -/
theorem negateY_twice : model.intervene (negateY * negateY) = model := by
  ext Z v
  cases Z with
  | X => rfl
  | Y => simp [negateY, ofFamily, model, CausalModel.intervene]

/-- The model `M_J` has no solution: if `Y` is true then `X = 6`, so `Y` must be false, and
conversely. -/
theorem rewire_no_solution : (model.intervene rewire).solutions = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have hX := h X
  have hY := h Y
  simp only [CausalModel.intervene_mech, rewire, model] at hX hY
  revert hX hY
  generalize v X = x
  generalize v Y = y
  revert x y
  decide

/-- The model `M_{J ◦ J}` has exactly the two solutions `(6, true)` and `(0, false)`. -/
theorem rewire_twice_solutions (v : TotalSetting Val) :
    v ∈ (model.intervene (rewire * rewire)).solutions ↔
      (v X = 6 ∧ v Y = true) ∨ (v X = 0 ∧ v Y = false) := by
  constructor
  · intro h
    have hX := h X
    have hY := h Y
    simp only [CausalModel.intervene_mech, Interventional.mul_apply, rewire, model,
      Bool.not_not] at hX hY
    revert hX hY
    generalize v X = x
    generalize v Y = y
    revert x y
    decide
  · intro h Z
    cases Z with
    | X =>
      simp only [CausalModel.intervene_mech, Interventional.mul_apply, rewire]
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
    | Y =>
      simp only [CausalModel.intervene_mech, Interventional.mul_apply, rewire, model,
        Bool.not_not]
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]

end CausalAbstraction.Examples.Example1
