import LeanInterp.SwarmCollusion.AttritionPerfectBayesRules

/-!
# The two-type war as a perfect Bayesian equilibrium (swarm collusion draft, Section 5.3)

`AttritionPrivate.lean` proves that the two-type plans are a Bayes–Nash equilibrium of the plan
game. The low mover concedes at once and the high mover moves once. The low holder concedes at
once and the high holder plans `Y` moves, a deterrent with `v_H ≤ Y κ` and `Y ≤ B`. Here we ask
whether the plans stay optimal after every history, as a perfect Bayesian equilibrium
(`AttritionPerfectBayes.lean`). The draft states no such model; this file adds it.

**The answer.** The plans extend to a perfect Bayesian equilibrium iff the deterrent is credible:
either `Y = B`, or `v_H ≤ κ (B − Y)` (`twoType_extendsToPerfectBayes_iff`).

* **Necessity** (`twoType_not_extendsToPerfectBayes`). By its plan, a high holder that has made
  `Y < B` moves concedes. If `v_H > κ (B − Y)`, fighting to the budget beats every mover and
  pays more than conceding, whatever the holder believes. So the instance of `privateWar_sanity`
  (`Y = 3`, `B = 4`, `v_H = 5/2`, `κ = 1`) is a Bayes–Nash equilibrium but no perfect Bayesian
  equilibrium (`privateWar_sanity_not_perfectBayes`).
* **Sufficiency** (`twoType_isPerfectBayes`). The rules and beliefs of
  `AttritionPerfectBayesRules.lean` form a perfect Bayesian equilibrium. On the path the beliefs
  follow Bayes' rule. Every belief we choose freely comes after a move of weight zero.

The same game, with `B = 4`, is repaired by raising the deterrent to `Y = B = 4`. The repaired
plans keep the two-move war with probability `1/4` (`privateWar_perfectBayes_repair`). Keeping
`Y = 3` and lowering the budget to `B = 3` also gives a perfect Bayesian equilibrium, in a
different game (`privateWar_perfectBayes_sanity`). A deterrent short of the budget works when
`v_H ≤ κ (B − Y)` (`privateWar_perfectBayes_slack_sanity`, with `Y = 3` and `B = 6`).

## Main declarations

* `pbeMoverBelief_update`, `pbeHolderBelief_update`, `pbe_mover_rational`, `pbe_holder_rational`.
* `twoType_isPerfectBayes`, `twoType_extendsToPerfectBayes`, `twoType_not_extendsToPerfectBayes`,
  `twoType_extendsToPerfectBayes_iff`.
* `privateWar_sanity_not_perfectBayes`, `privateWar_perfectBayes_repair`,
  `privateWar_perfectBayes_sanity`, `privateWar_perfectBayes_slack_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### The equilibrium -/

section Equilibrium

variable {κ vL vH πL : ℝ} {Y B : ℕ}

/-- The mover's beliefs follow Bayes' rule wherever it applies. After the holder's first move the
mover is sure the holder is high, and stays sure while the high holder moves. After the high
holder's planned concession at node `Y`, no type moves, so the switch to the low belief is
free. -/
theorem pbeMoverBelief_update (hY1 : 1 ≤ Y) (k : ℕ) :
    BayesUpdate (pbeMoverBelief πL Y k) (pbeMoverBelief πL Y (k + 1))
      (pbeHolderStops κ vH Y B) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pbeMoverBelief, ite_eq_left rfl, pbeMoverBelief, ite_eq_right (by omega),
      ite_eq_left (by omega)]
    refine bayesUpdate_twoProbs_high ?_ ?_
    · simp [pbeHolderStops, concedeStop]
    · simp only [pbeHolderStops, Matrix.cons_val_one, Matrix.cons_val_zero,
        highHolderStop_of_le (Nat.zero_le Y)]
      omega
  rcases lt_trichotomy k Y with hlt | rfl | hgt
  · rw [pbeMoverBelief, ite_eq_right hk0.ne', ite_eq_left hlt.le, pbeMoverBelief,
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact bayesUpdate_highBelief _ _
  · refine bayesUpdate_of_moveMass_eq_zero ?_
    rw [pbeMoverBelief, ite_eq_right hk0.ne', ite_eq_left le_rfl, moveMass_highBelief]
    simp [pbeHolderStops, highHolderStop_of_le le_rfl]
  · rw [pbeMoverBelief, ite_eq_right hk0.ne', ite_eq_right (by omega), pbeMoverBelief,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact bayesUpdate_lowBelief _ _

/-- The holder's beliefs follow Bayes' rule wherever it applies. Every later mover move is off
the path: the high mover concedes at node `1` and the low mover never moves. So each switch of
belief happens after a move of weight zero. -/
theorem pbeHolderBelief_update (hY1 : 1 ≤ Y) (hY : vH ≤ Y * κ) (k : ℕ) :
    BayesUpdate (pbeHolderBelief Y k) (pbeHolderBelief Y (k + 1)) (pbeMoverStops κ vH Y B)
      (k + 1) := by
  by_cases hk1 : Y ≤ k + 1
  · have hnext : pbeHolderBelief Y (k + 1) = highBelief := by
      rw [pbeHolderBelief, ite_eq_left (Or.inr hk1)]
    rw [hnext]
    by_cases hk : k = 0 ∨ Y ≤ k
    · rw [pbeHolderBelief, ite_eq_left hk]
      exact bayesUpdate_highBelief _ _
    · rw [pbeHolderBelief, ite_eq_right hk]
      exact bayesUpdate_of_moveMass_eq_zero (by simp [moveMass_lowBelief, pbeMoverStops,
        concedeStop])
  · have hnext : pbeHolderBelief Y (k + 1) = lowBelief := by
      rw [pbeHolderBelief, ite_eq_right (by omega)]
    rw [hnext]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pbeHolderBelief, ite_eq_left (Or.inl rfl)]
      exact bayesUpdate_of_moveMass_eq_zero (by simp [moveMass_highBelief, pbeMoverStops,
        highMoverStop_one hY1 hY])
    · rw [pbeHolderBelief, ite_eq_right (by omega)]
      exact bayesUpdate_lowBelief _ _

/-- Every mover type's rule is a best continuation at every node. The low mover concedes, which
is always best. The high mover's rule at the start is its Bayes–Nash plan; at nodes `1, …, Y` see
`highMover_mid_optimal`, and later see `highMover_late_optimal`. -/
theorem pbe_mover_rational (hκ : 0 < κ) (hπ0 : 0 < πL) (hπ1 : πL < 1) (hvL : vL ≤ κ)
    (hvH : κ ≤ πL * vH) (hY : vH ≤ Y * κ) (hYB : Y ≤ B) (hκvH : κ ≤ vH)
    (hμM : ∀ k, IsBelief (pbeMoverBelief πL Y k)) (i : Fin 2) (k x : ℕ) (hkx : k ≤ x)
    (hxB : x ≤ B) :
    moverContPayoff κ (twoValues vL vH i) (pbeMoverBelief πL Y k) (pbeHolderStops κ vH Y B) k x ≤
      moverContPayoff κ (twoValues vL vH i) (pbeMoverBelief πL Y k) (pbeHolderStops κ vH Y B) k
        (pbeMoverStops κ vH Y B i k) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, twoValues, pbeMoverStops, Matrix.cons_val_zero,
      concedeStop]
    exact mover_concede_optimal hvL hκ.le (hμM k).1 _ k x
  simp only [Fin.mk_one, Fin.isValue, twoValues, pbeMoverStops, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- At the start the high mover's rule is its Bayes–Nash plan.
    have hplans : (fun j => pbeHolderStops κ vH Y B j 0 - 0) = holderPlans Y := by
      funext j
      fin_cases j <;> simp [pbeHolderStops, concedeStop, highHolderStop_of_le, holderPlans]
    have hbne := ((twoType_isBayesNash hκ hπ0 hπ1 hvL hvH hY hYB).1 1).2 x hxB
    rw [moverContPayoff, moverContPayoff, hplans, pbeMoverBelief, ite_eq_left rfl,
      highMoverStop_zero, Nat.sub_zero, Nat.sub_zero]
    simpa only [twoValues, moverPlans, Matrix.cons_val_one, Matrix.cons_val_zero] using hbne
  rcases le_or_gt k Y with hkY | hYk
  · rw [moverContPayoff, moverContPayoff, pbeMoverBelief, ite_eq_right hk0.ne', ite_eq_left hkY,
      moverExpectedPayoff_highBelief, moverExpectedPayoff_highBelief]
    simp only [pbeHolderStops, Matrix.cons_val_one, Matrix.cons_val_zero,
      highHolderStop_of_le hkY]
    exact highMover_mid_optimal hκ.le hk0.ne' hkY hkx hxB
  · rw [moverContPayoff, moverContPayoff, pbeMoverBelief, ite_eq_right hk0.ne',
      ite_eq_right (by omega), moverExpectedPayoff_lowBelief, moverExpectedPayoff_lowBelief]
    simp only [pbeHolderStops, Matrix.cons_val_zero, concedeStop, Nat.sub_self]
    exact highMover_late_optimal hκvH hYk hkx hxB

/-- Every holder type's rule is a best continuation at every node. The low holder concedes, which
is always best. Before node `Y` the high holder expects the mover to concede next, so fighting on
pays `v_H − κ ≥ 0`. From node `Y` on see `highHolder_late_optimal`. -/
theorem pbe_holder_rational (hκ : 0 < κ) (hvL : vL ≤ κ) (hY : vH ≤ Y * κ) (hYB : Y ≤ B)
    (hcred : Y < B → vH ≤ κ * ((B : ℝ) - Y)) (hκvH : κ ≤ vH) (hY1 : 1 ≤ Y)
    (hσ : ∀ i, IsStopRule B (pbeMoverStops κ vH Y B i))
    (hμH : ∀ k, IsBelief (pbeHolderBelief Y k)) (j : Fin 2) (k y : ℕ) (hky : k ≤ y)
    (hyB : y ≤ B) :
    holderContPayoff κ (twoValues vL vH j) (pbeHolderBelief Y k) (pbeMoverStops κ vH Y B) k y ≤
      holderContPayoff κ (twoValues vL vH j) (pbeHolderBelief Y k) (pbeMoverStops κ vH Y B) k
        (pbeHolderStops κ vH Y B j k) := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, twoValues, pbeHolderStops, Matrix.cons_val_zero,
      concedeStop]
    exact holder_concede_optimal hvL hκ.le (hμH k).1 hσ k y
  simp only [Fin.mk_one, Fin.isValue, twoValues, pbeHolderStops, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rcases le_or_gt B k with hBk | hkB
  · -- No move is left at node `B`.
    obtain rfl : k = y := by omega
    rw [(isStopRule_highHolderStop hκ.le hYB k).2.1 hBk]
  rcases lt_or_ge k Y with hkY | hYk
  · -- Before node `Y` the holder expects the mover to concede at its next node.
    have hpay : ∀ y', holderContPayoff κ vH (pbeHolderBelief Y k) (pbeMoverStops κ vH Y B) k y' =
        holderPlanPayoff κ vH 1 (y' - k) := by
      intro y'
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [holderContPayoff, pbeHolderBelief, ite_eq_left (Or.inl rfl),
          holderExpectedPayoff_highBelief]
        simp [pbeMoverStops, highMoverStop_one hY1 hY]
      · rw [holderContPayoff, pbeHolderBelief, ite_eq_right (by omega),
          holderExpectedPayoff_lowBelief]
        simp [pbeMoverStops, concedeStop]
    rw [hpay, hpay, highHolderStop_of_le hkY.le, holderPlanPayoff_left_one,
      holderPlanPayoff_left_one, ite_eq_right (show ¬ Y - k = 0 by omega)]
    split_ifs <;> linarith
  · -- From node `Y` on the holder expects the mover to fight to the budget.
    have hplan : pbeMoverStops κ vH Y B 1 (k + 1) - k = B - k := by
      simp [pbeMoverStops, highMoverStop_of_lt (show Y < k + 1 by omega),
        max_eq_right (show k + 1 ≤ B by omega)]
    rw [holderContPayoff, holderContPayoff, pbeHolderBelief, ite_eq_left (Or.inr hYk),
      holderExpectedPayoff_highBelief, holderExpectedPayoff_highBelief, hplan]
    exact highHolder_late_optimal hYk hkB hky hyB (hcred (by omega)) hκ.le

/-- **The two-type plans as a perfect Bayesian equilibrium.** Take the hypotheses of
`twoType_isBayesNash` and a credible deterrent: if `Y < B`, then `v_H ≤ κ (B − Y)`. Then the rules
`pbeMoverStops` and `pbeHolderStops`, with the beliefs `pbeMoverBelief` and `pbeHolderBelief`,
are a perfect Bayesian equilibrium. -/
theorem twoType_isPerfectBayes (hκ : 0 < κ) (hπ0 : 0 < πL) (hπ1 : πL < 1) (hvL : vL ≤ κ)
    (hvH : κ ≤ πL * vH) (hY : vH ≤ Y * κ) (hYB : Y ≤ B)
    (hcred : Y < B → vH ≤ κ * ((B : ℝ) - Y)) :
    IsPerfectBayes κ B (twoValues vL vH) (twoProbs πL) (pbeMoverStops κ vH Y B)
      (pbeHolderStops κ vH Y B) (pbeMoverBelief πL Y) (pbeHolderBelief Y) := by
  have hvH0 : 0 < vH := pos_of_mul_pos_right (hκ.trans_le hvH) hπ0.le
  have hκvH : κ ≤ vH := hvH.trans (by nlinarith)
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) < Y := pos_of_mul_pos_left (hvH0.trans_le hY) hκ.le
    exact_mod_cast this
  have hσ : ∀ i, IsStopRule B (pbeMoverStops κ vH Y B i) := Fin.forall_fin_two.mpr
    ⟨isStopRule_concedeStop B, isStopRule_highMoverStop hκ.le hY1 hYB hY⟩
  have hτ : ∀ j, IsStopRule B (pbeHolderStops κ vH Y B j) := Fin.forall_fin_two.mpr
    ⟨isStopRule_concedeStop B, isStopRule_highHolderStop hκ.le hYB⟩
  have hμM : ∀ k, IsBelief (pbeMoverBelief πL Y k) := fun k => by
    unfold pbeMoverBelief
    split_ifs
    · exact isBelief_twoProbs hπ0.le hπ1.le
    · exact isBelief_highBelief
    · exact isBelief_lowBelief
  have hμH : ∀ k, IsBelief (pbeHolderBelief Y k) := fun k => by
    unfold pbeHolderBelief
    split_ifs
    · exact isBelief_highBelief
    · exact isBelief_lowBelief
  refine
    { mover_rule := hσ
      holder_rule := hτ
      mover_belief := hμM
      holder_belief := hμH
      mover_prior := by rw [pbeMoverBelief, ite_eq_left rfl]
      holder_first := ?_
      mover_update := pbeMoverBelief_update hY1
      holder_update := pbeHolderBelief_update hY1 hY
      mover_rational := pbe_mover_rational hκ hπ0 hπ1 hvL hvH hY hYB hκvH hμM
      holder_rational := pbe_holder_rational hκ hvL hY hYB hcred hκvH hY1 hσ hμH }
  rw [pbeHolderBelief, ite_eq_left (Or.inl rfl)]
  exact bayesUpdate_twoProbs_high (by simp [pbeMoverStops, concedeStop])
    (by simp [pbeMoverStops, highMoverStop_zero])

/-- Under the hypotheses of `twoType_isPerfectBayes`, the two-type plans extend to a perfect
Bayesian equilibrium. -/
theorem twoType_extendsToPerfectBayes (hκ : 0 < κ) (hπ0 : 0 < πL) (hπ1 : πL < 1) (hvL : vL ≤ κ)
    (hvH : κ ≤ πL * vH) (hY : vH ≤ Y * κ) (hYB : Y ≤ B)
    (hcred : Y < B → vH ≤ κ * ((B : ℝ) - Y)) :
    ExtendsToPerfectBayes κ B (twoValues vL vH) (twoProbs πL) moverPlans (holderPlans Y) :=
  ⟨_, _, _, _, twoType_isPerfectBayes hκ hπ0 hπ1 hvL hvH hY hYB hcred,
    Fin.forall_fin_two.mpr ⟨rfl, by simp [pbeMoverStops, highMoverStop_zero, moverPlans]⟩,
    Fin.forall_fin_two.mpr ⟨rfl, by simp [pbeHolderStops, highHolderStop_of_le, holderPlans]⟩⟩

/-- **A deterrent short of the budget must be credible.** If `Y < B` and `κ (B − Y) < v_H`, the
two-type plans extend to no perfect Bayesian equilibrium, whatever the off-path rules and
beliefs. By its plan the high holder concedes at node `Y`. By
`IsPerfectBayes.holder_value_le_of_concede` that needs `v_H ≤ κ (B − Y)`. -/
theorem twoType_not_extendsToPerfectBayes (hκ : 0 ≤ κ) (hYB : Y < B)
    (hcred : κ * ((B : ℝ) - Y) < vH) :
    ¬ ExtendsToPerfectBayes κ B (twoValues vL vH) (twoProbs πL) moverPlans (holderPlans Y) := by
  rintro ⟨σ, τ, μM, μH, h, -, hτ⟩
  have h0 : τ 1 0 = Y := hτ 1
  have hstop : τ 1 Y = Y := by
    rw [(h.holder_rule 1).stop_eq_of_le (Nat.zero_le Y) h0.ge, h0]
  have hle := h.holder_value_le_of_concede hκ hYB hstop
  simp only [twoValues, Matrix.cons_val_one, Matrix.cons_val_zero] at hle
  linarith

/-- **When the two-type plans are perfect.** Under the hypotheses of `twoType_isBayesNash`, the
plans extend to a perfect Bayesian equilibrium iff the deterrent is credible: `Y = B`, or
`v_H ≤ κ (B − Y)`. -/
theorem twoType_extendsToPerfectBayes_iff (hκ : 0 < κ) (hπ0 : 0 < πL) (hπ1 : πL < 1)
    (hvL : vL ≤ κ) (hvH : κ ≤ πL * vH) (hY : vH ≤ Y * κ) (hYB : Y ≤ B) :
    ExtendsToPerfectBayes κ B (twoValues vL vH) (twoProbs πL) moverPlans (holderPlans Y) ↔
      (Y < B → vH ≤ κ * ((B : ℝ) - Y)) :=
  ⟨fun h hlt => not_lt.mp fun hgt => twoType_not_extendsToPerfectBayes hκ.le hlt hgt h,
    twoType_extendsToPerfectBayes hκ hπ0 hπ1 hvL hvH hY hYB⟩

end Equilibrium

/-! ### Instances -/

/-- **The instance of `privateWar_sanity` is not perfect.** Values `1/2` and `5/2` with
probability `1/2` each, `κ = 1`, `Y = 3` and `B = 4`. The plans are a Bayes–Nash equilibrium, but
a high holder that has made three moves gains `5/2 − 1 > 0` by fighting its last move. -/
theorem privateWar_sanity_not_perfectBayes :
    ¬ ExtendsToPerfectBayes 1 4 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans
      (holderPlans 3) :=
  twoType_not_extendsToPerfectBayes (by norm_num) (by norm_num) (by norm_num)

/-- **The repaired instance.** The game of `privateWar_sanity` keeps its budget `B = 4`. Raising
the deterrent to the budget, `Y = B = 4`, gives a perfect Bayesian equilibrium. The war still
lasts two moves with probability `1/4`, and no player exhausts its budget. -/
theorem privateWar_perfectBayes_repair :
    ExtendsToPerfectBayes 1 4 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans
        (holderPlans 4) ∧
      ∑ i, ∑ j, twoProbs (1 / 2) i * twoProbs (1 / 2) j *
        (if 1 < (warMoves (moverPlans i) (holderPlans 4 j)).1 +
          (warMoves (moverPlans i) (holderPlans 4 j)).2 then 1 else 0) = 1 / 4 ∧
      ∀ i j, (warMoves (moverPlans i) (holderPlans 4 j)).1 < 4 ∧
        (warMoves (moverPlans i) (holderPlans 4 j)).2 < 4 := by
  refine ⟨twoType_extendsToPerfectBayes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (fun h => absurd h (lt_irrefl 4)), ?_,
    twoType_budgets_slack (by norm_num) (by norm_num)⟩
  rw [twoType_long_war _ (by norm_num)]
  norm_num

/-- **A smaller budget.** This game lowers the budget of `privateWar_sanity` to `B = 3` and keeps
`Y = 3`. With the deterrent at the budget, the same values give a perfect Bayesian equilibrium.
The war still lasts two moves with probability `1/4`, and no player exhausts its budget. -/
theorem privateWar_perfectBayes_sanity :
    ExtendsToPerfectBayes 1 3 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans
        (holderPlans 3) ∧
      ∑ i, ∑ j, twoProbs (1 / 2) i * twoProbs (1 / 2) j *
        (if 1 < (warMoves (moverPlans i) (holderPlans 3 j)).1 +
          (warMoves (moverPlans i) (holderPlans 3 j)).2 then 1 else 0) = 1 / 4 ∧
      ∀ i j, (warMoves (moverPlans i) (holderPlans 3 j)).1 < 3 ∧
        (warMoves (moverPlans i) (holderPlans 3 j)).2 < 3 := by
  refine ⟨twoType_extendsToPerfectBayes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (fun h => absurd h (lt_irrefl 3)), ?_,
    twoType_budgets_slack (by norm_num) (by norm_num)⟩
  rw [twoType_long_war _ (by norm_num)]
  norm_num

/-- **A credible deterrent short of the budget.** The same values with `Y = 3` and `B = 6` give a
perfect Bayesian equilibrium, since `v_H = 5/2 ≤ κ (B − Y) = 3`. This instance exercises the
credibility condition with `Y < B`. -/
theorem privateWar_perfectBayes_slack_sanity :
    ExtendsToPerfectBayes 1 6 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans
      (holderPlans 3) :=
  twoType_extendsToPerfectBayes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)

end LeanInterp.SwarmCollusion
