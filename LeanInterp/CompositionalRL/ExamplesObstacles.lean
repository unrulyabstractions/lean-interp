import LeanInterp.CompositionalRL.StaticObstacles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Proposition 24: the pushout half fails

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Proposition 24 and Example 1.

The paper states that the square of the MDP `M°₁₂` punctured at `O₁ ∪ O₂`, the MDPs `M°₁`, `M°₂`
punctured at one set each, and `M` is both a pullback and a pushout. The pullback half holds
(`punctureUnionIsLimit`). We show that the pushout half does not.

The MDP `exO` has three states `x`, `y`, `z`.

* At `x` and at `y` there is one action that stays.
* At `z` there is one action `go` whose next state is `x` or `y`, each with probability `1/2`.

Take the obstacles `O₁ = {x}` and `O₂ = {y}`. The action `go` reaches both obstacles. It is not an
action of `M°₁`, because it can reach `x`. It is not an action of `M°₂`, because it can reach `y`.
So the glued MDP `M°₁ ∪_{M°₁₂} M°₂` has no copy of `go`, and it cannot be `M`.

We make this precise: two morphisms out of `exO` that agree on both punctured pieces and differ
on `go`. A pushout would force them to be equal.

Main declarations:

* `exO`: the MDP with the action `go`.
* `not_pushout`: **the square of Proposition 24 is not a pushout cocone for `exO`.**
-/

open CategoryTheory CategoryTheory.Limits

namespace LeanInterp.CompositionalRL

namespace Examples

/-- The even split between the first two states. -/
noncomputable def halfHalf : FinDist (Fin 3) :=
  FinDist.ofFintype (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)
    (fun s => by fin_cases s <;> simp)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- States `x = 0`, `y = 1`, `z = 2`. Actions `stayX = 0`, `stayY = 1`, `go = 2`. -/
@[reducible] noncomputable def exO : CMDP.{0} where
  S := Fin 3
  A := Fin 3
  state := (![0, 1, 2] : Fin 3 → Fin 3)
  trans := (![FinDist.point 0, FinDist.point 1, halfHalf] : Fin 3 → FinDist (Fin 3))
  reward := fun _ => 0

/-- `exO` with the action `go` doubled. -/
@[reducible] noncomputable def exO2 : CMDP.{0} where
  S := Fin 3
  A := Fin 4
  state := (![0, 1, 2, 2] : Fin 4 → Fin 3)
  trans := (![FinDist.point 0, FinDist.point 1, halfHalf, halfHalf] : Fin 4 → FinDist (Fin 3))
  reward := fun _ => 0

/-- Send `go` to the first copy. -/
noncomputable def toFirst : exO ⟶ exO2 where
  onState := id
  onAction := (![0, 1, 2] : Fin 3 → Fin 4)
  state_comm a := by fin_cases a <;> rfl
  trans_comm a := by
    rw [FinDist.map_id]
    fin_cases a <;> rfl
  reward_comm _ := rfl

/-- Send `go` to the second copy. -/
noncomputable def toSecond : exO ⟶ exO2 where
  onState := id
  onAction := (![0, 1, 3] : Fin 3 → Fin 4)
  state_comm a := by fin_cases a <;> rfl
  trans_comm a := by
    rw [FinDist.map_id]
    fin_cases a <;> rfl
  reward_comm _ := rfl

/-- The two morphisms differ, since they send `go` to different actions. -/
theorem toFirst_ne_toSecond : toFirst ≠ toSecond := fun h => by
  have := congrArg (fun k => k.onAction 2) h
  simp [toFirst, toSecond] at this

/-- The even split gives weight `1/2` to the first state. -/
theorem halfHalf_zero : halfHalf 0 = 1 / 2 := by simp [halfHalf]

/-- The even split gives weight `1/2` to the second state. -/
theorem halfHalf_one : halfHalf 1 = 1 / 2 := by simp [halfHalf]

/-- The action `go` does not survive puncturing at `x`. -/
theorem go_not_survive_x (a : (exO.puncture {0}).A) : a.val ≠ 2 := by
  intro h
  have := a.property.2 0 (by
    rw [h]
    change halfHalf 0 ≠ 0
    rw [halfHalf_zero]
    norm_num)
  exact this rfl

/-- The action `go` does not survive puncturing at `y`. -/
theorem go_not_survive_y (a : (exO.puncture {1}).A) : a.val ≠ 2 := by
  intro h
  have := a.property.2 1 (by
    rw [h]
    change halfHalf 1 ≠ 0
    rw [halfHalf_one]
    norm_num)
  exact this rfl

/-- **Proposition 24, pushout half, fails.** The commuting square of `exO` punctured at `{x}`,
at `{y}` and at both is not a pushout square. The two morphisms `toFirst` and `toSecond` agree on
both punctured pieces and differ on `go`. -/
theorem not_pushout :
    IsEmpty (IsColimit (PushoutCocone.mk (exO.punctureIncl {0}) (exO.punctureIncl {1})
      (CMDP.punctureUnion_condition exO {0} {1}))) := by
  refine ⟨fun h => toFirst_ne_toSecond (PushoutCocone.IsColimit.hom_ext h ?_ ?_)⟩
  · refine CMDP.Hom.ext rfl (funext fun a => ?_)
    obtain ⟨a, ha⟩ := a
    change toFirst.onAction a = toSecond.onAction a
    have := go_not_survive_x ⟨a, ha⟩
    change a ≠ 2 at this
    fin_cases a <;> simp_all [toFirst, toSecond]
  · refine CMDP.Hom.ext rfl (funext fun a => ?_)
    obtain ⟨a, ha⟩ := a
    change toFirst.onAction a = toSecond.onAction a
    have := go_not_survive_y ⟨a, ha⟩
    change a ≠ 2 at this
    fin_cases a <;> simp_all [toFirst, toSecond]

end Examples

end LeanInterp.CompositionalRL
