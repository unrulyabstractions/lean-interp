import LeanInterp.CompositionalRL.Pullback
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pullbacks: a pair that does not factor

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Theorem 8, Definition 10 and Proposition 11,
and Remark 13 on pullbacks over the point.

The pullback of two MDPs over a third is built with the conditional product of the two
transitions. It is universal only for **conditionally independent** pairs. We show that this
hypothesis cannot be dropped.

The MDP `coin` has two states `0` and `1`. At `0` the one action goes to `0` or `1` with
probability `1/2` each. At `1` the one action stays. Its rewards are all `0`, so `coin` maps to
the point. Take the pair `(id, id)` of `coin` into itself over the point. It commutes with the
maps to the point, since the map to the point is unique. The pair moves to the same state in
both copies, so the law of `(α n, β n)` is concentrated on the diagonal. The conditional product
over the point is the independent product, which puts weight `1/4` on `(0, 1)`. So the pair is not
conditionally independent, and by `exists_lift_iff` it has no factorization through the pullback.

Main declarations:

* `coin`: the MDP.
* `coin_not_condIndep`: the pair `(id, id)` is not conditionally independent over the point.
* `coin_no_lift`: **it does not factor through the pullback of `coin → pt ← coin`.**
-/

open CategoryTheory

namespace LeanInterp.CompositionalRL

namespace Examples

/-- The fair coin on two states. -/
noncomputable def fair : FinDist (Fin 2) :=
  FinDist.ofFintype (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun s => by fin_cases s <;> simp)
    (by simp [Fin.sum_univ_two]; norm_num)

/-- A random state `0` that flips a fair coin, and an absorbing state `1`. -/
@[reducible] noncomputable def coin : CMDP.{0} where
  S := Fin 2
  A := Fin 2
  state := (![0, 1] : Fin 2 → Fin 2)
  trans := (![fair, FinDist.point 1] : Fin 2 → FinDist (Fin 2))
  reward := fun _ => 0

/-- The map from `coin` to the point. -/
noncomputable def coinToPt : coin ⟶ CMDP.pt.{0} 0 := CMDP.toPt coin 0 fun _ => rfl

/-- The identity pair of `coin` commutes over the point, since the map to the point is unique. -/
theorem coin_comm : 𝟙 coin ≫ coinToPt = 𝟙 coin ≫ coinToPt := rfl

/-- **The pair `(id, id)` is not conditionally independent over the point.** -/
theorem coin_not_condIndep : ¬ CMDP.CondIndep (m₁ := coinToPt) (m₂ := coinToPt)
    (𝟙 coin) (𝟙 coin) coin_comm := by
  intro h
  have h0 := congrArg (fun μ : FinDist (Fin 2 × Fin 2) => μ (0, 1)) (h 0)
  change ((fair).map (fun n => (n, n))) (0, 1) = _ at h0
  rw [FinDist.map_apply_fintype] at h0
  have hl : ∑ s with ((s, s) : Fin 2 × Fin 2) = (0, 1), fair.weight s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have := (Finset.mem_filter.1 hs).2
    simp only [Prod.mk.injEq] at this
    exact absurd (this.1.symm.trans this.2) (by decide)
  rw [hl] at h0
  change 0 = FinDist.condWeight _ _ _ _ ((0, 1) : Fin 2 × Fin 2) at h0
  unfold FinDist.condWeight at h0
  have hc : coinToPt.onState ((0 : Fin 2), (1 : Fin 2)).1
      = coinToPt.onState ((0 : Fin 2), (1 : Fin 2)).2 := Subsingleton.elim _ _
  simp only [hc, ↓reduceIte] at h0
  have e0 : (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0)).weight 0 = 1 / 2 := by
    change fair 0 = _
    simp [fair]
  have e1 : (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0)).weight 1 = 1 / 2 := by
    change fair 1 = _
    simp [fair]
  have e2 : (FinDist.map coinToPt.onState (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0))).weight
      (coinToPt.onState (0 : Fin 2)) = 1 := by
    rw [FinDist.eq_point_of_subsingleton (FinDist.map _ _) (coinToPt.onState (0 : Fin 2))]
    simp [FinDist.point]
  change 0 = (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0)).weight 0 *
    (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0)).weight 1 /
    (FinDist.map coinToPt.onState (coin.trans ((𝟙 coin : coin ⟶ coin).onAction 0))).weight
      (coinToPt.onState (0 : Fin 2)) at h0
  rw [e0, e1, e2] at h0
  linarith

/-- **The pair `(id, id)` does not factor through the pullback of `coin → pt ← coin`.** The
hypothesis of Proposition 11 cannot be dropped. -/
theorem coin_no_lift : ¬ ∃ k : coin ⟶ CMDP.pb coinToPt coinToPt,
    k ≫ CMDP.pbFst coinToPt coinToPt = 𝟙 coin ∧ k ≫ CMDP.pbSnd coinToPt coinToPt = 𝟙 coin :=
  fun h => coin_not_condIndep ((CMDP.exists_lift_iff _ _ coin_comm).1 h)

end Examples

end LeanInterp.CompositionalRL
