import LeanInterp.SwarmCollusion.AttritionPerfectBayes

/-!
# Off-path rules for the two-type war (swarm collusion draft, Section 5.3)

`AttritionPrivate.lean` gives two-type plans that form a Bayes–Nash equilibrium. The low mover
concedes at once and the high mover moves once. The low holder concedes at once and the high
holder plans `Y` moves. This file builds the pieces that extend those plans to every history:
point beliefs, a stopping rule for each type, and the facts that make the high types' rules
optimal. `AttritionPerfectBayesTwoType.lean` assembles them into a perfect Bayesian equilibrium.
The draft states no such model; this file adds it.

**The rules.** Low types concede at every node (`concedeStop`).

* The high mover moves once at the start. At its nodes `1, …, Y` it fights to the budget iff it
  can still win (`Y < B`) and the moves it needs cost less than `v_H` (`HighMoverFights`). It
  concedes at node `1`, since `v_H ≤ Y κ`. After node `Y` it fights to the budget
  (`highMoverStop`).
* The high holder concedes at node `Y`, its plan. After node `Y` it fights to the budget iff
  that costs less than `v_H` (`HighHolderFights`, `highHolderStop`).

**The beliefs.** The mover starts at the prior, is sure the holder is high at nodes `1, …, Y`,
and is sure it is low after that (`pbeMoverBelief`). The holder is sure the mover is high at its
node `0` and from node `Y` on, and sure it is low in between (`pbeHolderBelief`).

**Why the high types' rules are optimal.** Believing the holder high, the high mover needs
`Y + 1 − k` more moves to win at its node `k ≤ Y` (`highMover_mid_optimal`). Believing it low,
one move wins (`highMover_late_optimal`). From its node `Y` on, the high holder faces a mover
that fights to the budget, so it can win only by fighting to the budget too
(`highHolder_late_optimal`).

## Main declarations

* `lowBelief`, `highBelief`, payoff and update lemmas for point beliefs.
* `concedeStop`, `HighMoverFights`, `highMoverStop`, `HighHolderFights`, `highHolderStop`,
  `isStopRule_highMoverStop`, `isStopRule_highHolderStop`.
* `pbeMoverStops`, `pbeHolderStops`, `pbeMoverBelief`, `pbeHolderBelief`.
* `highMover_mid_optimal`, `highMover_late_optimal`, `highHolder_late_optimal`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### Point beliefs -/

/-- The belief that the other player is surely the low type (index `0`). -/
def lowBelief : Fin 2 → ℝ := ![1, 0]

/-- The belief that the other player is surely the high type (index `1`). -/
def highBelief : Fin 2 → ℝ := ![0, 1]

/-- The low point belief is a probability law. -/
theorem isBelief_lowBelief : IsBelief lowBelief :=
  ⟨fun j => by fin_cases j <;> norm_num [lowBelief], by norm_num [lowBelief, Fin.sum_univ_two]⟩

/-- The high point belief is a probability law. -/
theorem isBelief_highBelief : IsBelief highBelief :=
  ⟨fun j => by fin_cases j <;> norm_num [highBelief], by norm_num [highBelief, Fin.sum_univ_two]⟩

/-- The two-type prior is a probability law when `0 ≤ π_L ≤ 1`. -/
theorem isBelief_twoProbs {πL : ℝ} (h0 : 0 ≤ πL) (h1 : πL ≤ 1) : IsBelief (twoProbs πL) :=
  ⟨fun j => by fin_cases j <;> simp [twoProbs, h0, h1],
    by simp [twoProbs, Fin.sum_univ_two]⟩

/-- Against a surely low holder, the mover's expected payoff is its payoff against the low plan. -/
theorem moverExpectedPayoff_lowBelief (κ v : ℝ) (plan : Fin 2 → ℕ) (x : ℕ) :
    moverExpectedPayoff κ v lowBelief plan x = moverPlanPayoff κ v x (plan 0) := by
  simp [moverExpectedPayoff, Fin.sum_univ_two, lowBelief]

/-- Against a surely high holder, the mover's expected payoff is its payoff against the high
plan. -/
theorem moverExpectedPayoff_highBelief (κ v : ℝ) (plan : Fin 2 → ℕ) (x : ℕ) :
    moverExpectedPayoff κ v highBelief plan x = moverPlanPayoff κ v x (plan 1) := by
  simp [moverExpectedPayoff, Fin.sum_univ_two, highBelief]

/-- Against a surely low mover, the holder's expected payoff is its payoff against the low
plan. -/
theorem holderExpectedPayoff_lowBelief (κ w : ℝ) (plan : Fin 2 → ℕ) (y : ℕ) :
    holderExpectedPayoff κ w lowBelief plan y = holderPlanPayoff κ w (plan 0) y := by
  simp [holderExpectedPayoff, Fin.sum_univ_two, lowBelief]

/-- Against a surely high mover, the holder's expected payoff is its payoff against the high
plan. -/
theorem holderExpectedPayoff_highBelief (κ w : ℝ) (plan : Fin 2 → ℕ) (y : ℕ) :
    holderExpectedPayoff κ w highBelief plan y = holderPlanPayoff κ w (plan 1) y := by
  simp [holderExpectedPayoff, Fin.sum_univ_two, highBelief]

/-- A surely low belief stays surely low after any move it allows. -/
theorem bayesUpdate_lowBelief (stop : Fin 2 → ℕ → ℕ) (k : ℕ) :
    BayesUpdate lowBelief lowBelief stop k := by
  intro _ j
  fin_cases j <;> simp [moveMass, Fin.sum_univ_two, lowBelief]

/-- A surely high belief stays surely high after any move it allows. -/
theorem bayesUpdate_highBelief (stop : Fin 2 → ℕ → ℕ) (k : ℕ) :
    BayesUpdate highBelief highBelief stop k := by
  intro _ j
  fin_cases j <;> simp [moveMass, Fin.sum_univ_two, highBelief]

/-- A surely low player is believed not to move where its low type concedes. -/
theorem moveMass_lowBelief (stop : Fin 2 → ℕ → ℕ) (k : ℕ) :
    moveMass lowBelief stop k = if k < stop 0 k then 1 else 0 := by
  simp [moveMass, Fin.sum_univ_two, lowBelief]

/-- A surely high player is believed not to move where its high type concedes. -/
theorem moveMass_highBelief (stop : Fin 2 → ℕ → ℕ) (k : ℕ) :
    moveMass highBelief stop k = if k < stop 1 k then 1 else 0 := by
  simp [moveMass, Fin.sum_univ_two, highBelief]

/-- If only the high type moves at node `k`, the prior updates to the high point belief. -/
theorem bayesUpdate_twoProbs_high {πL : ℝ} {stop : Fin 2 → ℕ → ℕ} {k : ℕ}
    (h0 : ¬ k < stop 0 k) (h1 : k < stop 1 k) : BayesUpdate (twoProbs πL) highBelief stop k := by
  intro _ j
  fin_cases j <;> simp [moveMass, Fin.sum_univ_two, twoProbs, highBelief, h0, h1]

/-! ### The stopping rules -/

/-- The rule of a low type: concede at every node. -/
def concedeStop (k : ℕ) : ℕ := k

/-- Conceding at every node is a stopping rule. -/
theorem isStopRule_concedeStop (B : ℕ) : IsStopRule B concedeStop :=
  fun _ => ⟨le_rfl, fun _ => rfl, Or.inl rfl⟩

/-- At its node `k ≤ Y`, believing the holder high, the high mover **fights** iff it can still
win (`Y < B`) and the `Y + 1 − k` moves it needs cost less than its value. -/
def HighMoverFights (κ vH : ℝ) (Y B k : ℕ) : Prop :=
  Y < B ∧ κ * ((Y : ℝ) + 1 - k) < vH

open Classical in
/-- The high mover's rule. It moves once at the start. At its nodes `1, …, Y` it fights to the
budget iff `HighMoverFights`, and otherwise concedes. After node `Y` it fights to the budget. -/
noncomputable def highMoverStop (κ vH : ℝ) (Y B k : ℕ) : ℕ :=
  if k = 0 then 1 else if k ≤ Y then (if HighMoverFights κ vH Y B k then B else k) else max k B

/-- At its node `k` past `Y`, believing the mover high and fighting to the budget, the high holder
**fights** iff the `B − k` moves it needs cost less than its value. -/
def HighHolderFights (κ vH : ℝ) (B k : ℕ) : Prop :=
  κ * ((B : ℝ) - k) < vH

open Classical in
/-- The high holder's rule. Through node `Y` it concedes at node `Y`, its plan. After node `Y` it
fights to the budget iff `HighHolderFights`, and otherwise concedes. -/
noncomputable def highHolderStop (κ vH : ℝ) (Y B k : ℕ) : ℕ :=
  if k ≤ Y then Y else if HighHolderFights κ vH B k then max k B else k

section Rules

variable {κ vH : ℝ} {Y B k : ℕ}

/-- The high mover moves once at the start. -/
theorem highMoverStop_zero : highMoverStop κ vH Y B 0 = 1 := by
  simp [highMoverStop]

/-- The high mover fights to the budget at a node `k ∈ [1, Y]` where it pays. -/
theorem highMoverStop_fight (hk0 : k ≠ 0) (hkY : k ≤ Y) (hf : HighMoverFights κ vH Y B k) :
    highMoverStop κ vH Y B k = B := by
  simp [highMoverStop, hk0, hkY, hf]

/-- The high mover concedes at a node `k ∈ [1, Y]` where fighting does not pay. -/
theorem highMoverStop_concede (hk0 : k ≠ 0) (hkY : k ≤ Y) (hf : ¬ HighMoverFights κ vH Y B k) :
    highMoverStop κ vH Y B k = k := by
  simp [highMoverStop, hk0, hkY, hf]

/-- Past node `Y` the high mover fights to the budget. -/
theorem highMoverStop_of_lt (hYk : Y < k) : highMoverStop κ vH Y B k = max k B := by
  simp [highMoverStop, show k ≠ 0 by omega, show ¬ k ≤ Y by omega]

/-- The high mover concedes at node `1`, since `v_H ≤ Y κ`. -/
theorem highMoverStop_one (hY1 : 1 ≤ Y) (hv : vH ≤ Y * κ) : highMoverStop κ vH Y B 1 = 1 := by
  refine highMoverStop_concede one_ne_zero hY1 fun hf => ?_
  have h := hf.2
  push_cast at h
  linarith

/-- Fighting at node `k` implies fighting at node `k + 1`: fewer moves remain. -/
theorem HighMoverFights.succ (hκ : 0 ≤ κ) (hf : HighMoverFights κ vH Y B k) :
    HighMoverFights κ vH Y B (k + 1) := by
  refine ⟨hf.1, ?_⟩
  have h := hf.2
  push_cast
  nlinarith

/-- Through node `Y` the high holder concedes at node `Y`. -/
theorem highHolderStop_of_le (hkY : k ≤ Y) : highHolderStop κ vH Y B k = Y := by
  simp [highHolderStop, hkY]

/-- Past node `Y` the high holder fights to the budget where it pays. -/
theorem highHolderStop_fight (hYk : Y < k) (hf : HighHolderFights κ vH B k) :
    highHolderStop κ vH Y B k = max k B := by
  simp [highHolderStop, show ¬ k ≤ Y by omega, hf]

/-- Past node `Y` the high holder concedes where fighting does not pay. -/
theorem highHolderStop_concede (hYk : Y < k) (hf : ¬ HighHolderFights κ vH B k) :
    highHolderStop κ vH Y B k = k := by
  simp [highHolderStop, show ¬ k ≤ Y by omega, hf]

/-- Fighting at node `k` implies fighting at node `k + 1`. -/
theorem HighHolderFights.succ (hκ : 0 ≤ κ) (hf : HighHolderFights κ vH B k) :
    HighHolderFights κ vH B (k + 1) := by
  unfold HighHolderFights at *
  push_cast
  nlinarith

/-- The high mover's rule is a stopping rule. -/
theorem isStopRule_highMoverStop (hκ : 0 ≤ κ) (hY1 : 1 ≤ Y) (hYB : Y ≤ B) (hv : vH ≤ Y * κ) :
    IsStopRule B (highMoverStop κ vH Y B) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [highMoverStop_zero, zero_add, highMoverStop_one hY1 hv]
    exact ⟨zero_le_one, fun hB => by omega, Or.inr rfl⟩
  rcases le_or_gt k Y with hkY | hYk
  · by_cases hf : HighMoverFights κ vH Y B k
    · have hYB' := hf.1
      rw [highMoverStop_fight hk0.ne' hkY hf]
      refine ⟨by omega, fun hB => by omega, Or.inr ?_⟩
      rcases lt_or_eq_of_le hkY with hlt | rfl
      · rw [highMoverStop_fight (by omega) hlt (hf.succ hκ)]
      · rw [highMoverStop_of_lt (Nat.lt_succ_self k), max_eq_right (by omega)]
    · rw [highMoverStop_concede hk0.ne' hkY hf]
      exact ⟨le_rfl, fun _ => rfl, Or.inl rfl⟩
  · rw [highMoverStop_of_lt hYk]
    refine ⟨le_max_left _ _, fun hB => max_eq_left hB, ?_⟩
    rcases le_or_gt B k with hB | hB
    · exact Or.inl (max_eq_left hB)
    · right
      rw [highMoverStop_of_lt (by omega), max_eq_right hB.le, max_eq_right (by omega)]

/-- The high holder's rule is a stopping rule. -/
theorem isStopRule_highHolderStop (hκ : 0 ≤ κ) (hYB : Y ≤ B) :
    IsStopRule B (highHolderStop κ vH Y B) := by
  intro k
  rcases lt_trichotomy k Y with hlt | rfl | hgt
  · rw [highHolderStop_of_le hlt.le, highHolderStop_of_le (by omega)]
    exact ⟨hlt.le, fun hB => by omega, Or.inr rfl⟩
  · rw [highHolderStop_of_le le_rfl]
    exact ⟨le_rfl, fun _ => rfl, Or.inl rfl⟩
  · by_cases hf : HighHolderFights κ vH B k
    · rw [highHolderStop_fight hgt hf]
      refine ⟨le_max_left _ _, fun hB => max_eq_left hB, ?_⟩
      rcases le_or_gt B k with hB | hB
      · exact Or.inl (max_eq_left hB)
      · right
        rw [highHolderStop_fight (by omega) (hf.succ hκ), max_eq_right hB.le,
          max_eq_right (by omega)]
    · rw [highHolderStop_concede hgt hf]
      exact ⟨le_rfl, fun _ => rfl, Or.inl rfl⟩

end Rules

/-! ### The profile -/

/-- The mover's rules: the low type concedes at every node; the high type follows
`highMoverStop`. -/
noncomputable def pbeMoverStops (κ vH : ℝ) (Y B : ℕ) : Fin 2 → ℕ → ℕ :=
  ![concedeStop, highMoverStop κ vH Y B]

/-- The holder's rules: the low type concedes at every node; the high type follows
`highHolderStop`. -/
noncomputable def pbeHolderStops (κ vH : ℝ) (Y B : ℕ) : Fin 2 → ℕ → ℕ :=
  ![concedeStop, highHolderStop κ vH Y B]

/-- The mover's beliefs about the holder: the prior at the start, surely high at nodes
`1, …, Y`, and surely low after the high holder's planned concession. -/
noncomputable def pbeMoverBelief (πL : ℝ) (Y k : ℕ) : Fin 2 → ℝ :=
  if k = 0 then twoProbs πL else if k ≤ Y then highBelief else lowBelief

/-- The holder's beliefs about the mover: surely high at node `0` and from node `Y` on, and
surely low at nodes `1, …, Y − 1`. -/
def pbeHolderBelief (Y k : ℕ) : Fin 2 → ℝ :=
  if k = 0 ∨ Y ≤ k then highBelief else lowBelief

/-! ### Optimality of the high types -/

/-- The mover's payoff against a holder that concedes at once: `v − κ` for any move, `0` for
none. -/
theorem moverPlanPayoff_right_zero (κ v : ℝ) (z : ℕ) :
    moverPlanPayoff κ v z 0 = if 0 < z then v - κ else 0 := by
  unfold moverPlanPayoff
  split_ifs with h
  · ring
  · simp [show z = 0 by omega]

/-- The holder's payoff against a mover that moves once more: `w − κ` for any answer, `0` for
none. -/
theorem holderPlanPayoff_left_one (κ w : ℝ) (y : ℕ) :
    holderPlanPayoff κ w 1 y = if y = 0 then 0 else w - κ := by
  unfold holderPlanPayoff
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy, show ¬ y < 1 by omega]

/-- The holder's payoff at its node `k < B` against a mover that fights to the budget: it wins
only by fighting to the budget too. -/
theorem holderPlanPayoff_budget (κ w : ℝ) {B k y : ℕ} (hky : k ≤ y) (hyB : y ≤ B) :
    holderPlanPayoff κ w (B - k) (y - k) =
      if y = B then w - κ * ((B : ℝ) - k) else -(κ * ((y : ℝ) - k)) := by
  unfold holderPlanPayoff
  by_cases hy : y = B
  · subst hy
    simp [Nat.cast_sub hky]
  · simp [show y - k < B - k by omega, hy, Nat.cast_sub hky]

/-- **The high mover at its nodes `1, …, Y`.** Believing the holder high, which concedes at node
`Y`, the high mover's rule is a best continuation. -/
theorem highMover_mid_optimal {κ vH : ℝ} {Y B k x : ℕ} (hκ : 0 ≤ κ) (hk0 : k ≠ 0) (hkY : k ≤ Y)
    (hkx : k ≤ x) (hxB : x ≤ B) :
    moverPlanPayoff κ vH (x - k) (Y - k) ≤
      moverPlanPayoff κ vH (highMoverStop κ vH Y B k - k) (Y - k) := by
  have hYk : ((Y - k : ℕ) : ℝ) = (Y : ℝ) - k := Nat.cast_sub hkY
  have hxk : (0 : ℝ) ≤ ((x - k : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hf : HighMoverFights κ vH Y B k
  · -- Fighting wins `v_H − κ (Y + 1 − k)`, which is positive; no plan does better.
    have hlt := hf.2
    rw [highMoverStop_fight hk0 hkY hf]
    unfold moverPlanPayoff
    rw [ite_eq_left (show Y - k < B - k by have := hf.1; omega), hYk]
    split_ifs
    · exact le_rfl
    · nlinarith
  · -- Conceding is worth `0`; fighting to a win is worth at most `0`.
    rw [highMoverStop_concede hk0 hkY hf, Nat.sub_self]
    unfold moverPlanPayoff
    rw [ite_eq_right (Nat.not_lt_zero _)]
    split_ifs with h
    · have hle : vH ≤ κ * ((Y : ℝ) + 1 - k) :=
        not_lt.mp fun hlt => hf ⟨by omega, hlt⟩
      rw [hYk]
      simp only [CharP.cast_eq_zero, mul_zero, neg_zero]
      linarith
    · simp only [CharP.cast_eq_zero, mul_zero, neg_zero, neg_nonpos]
      exact mul_nonneg hκ hxk

/-- **The high mover past node `Y`.** Believing the holder low, which concedes at once, fighting
to the budget is a best continuation when `κ ≤ v_H`. -/
theorem highMover_late_optimal {κ vH : ℝ} {Y B k x : ℕ} (hκv : κ ≤ vH) (hYk : Y < k)
    (hkx : k ≤ x) (hxB : x ≤ B) :
    moverPlanPayoff κ vH (x - k) 0 ≤ moverPlanPayoff κ vH (highMoverStop κ vH Y B k - k) 0 := by
  rw [highMoverStop_of_lt hYk, moverPlanPayoff_right_zero, moverPlanPayoff_right_zero]
  rcases eq_or_lt_of_le hkx with rfl | hlt
  · split_ifs <;> first | omega | linarith
  · rw [max_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

/-- **The high holder from node `Y` on.** Believing the mover high, which fights to the budget,
the high holder's rule is a best continuation at its node `k ∈ [Y, B)`. At node `Y` this needs
the credibility condition `v_H ≤ κ (B − Y)`. -/
theorem highHolder_late_optimal {κ vH : ℝ} {Y B k y : ℕ} (hYk : Y ≤ k) (hkB : k < B)
    (hky : k ≤ y) (hyB : y ≤ B) (hcred : vH ≤ κ * ((B : ℝ) - Y)) (hκ : 0 ≤ κ) :
    holderPlanPayoff κ vH (B - k) (y - k) ≤
      holderPlanPayoff κ vH (B - k) (highHolderStop κ vH Y B k - k) := by
  have hyk : (0 : ℝ) ≤ (y : ℝ) - k := by
    have : (k : ℝ) ≤ y := by exact_mod_cast hky
    linarith
  rcases eq_or_lt_of_le hYk with rfl | hlt
  · -- At node `Y` the high holder concedes; fighting to the budget is worth at most `0`.
    rw [highHolderStop_of_le le_rfl, holderPlanPayoff_budget κ vH hky hyB,
      holderPlanPayoff_budget κ vH le_rfl hkB.le, ite_eq_right hkB.ne]
    split_ifs
    · simp only [sub_self, mul_zero, neg_zero]
      linarith
    · simp only [sub_self, mul_zero, neg_zero, neg_nonpos]
      exact mul_nonneg hκ hyk
  · by_cases hf : HighHolderFights κ vH B k
    · -- Fighting to the budget wins `v_H − κ (B − k) > 0`.
      have hf' : κ * ((B : ℝ) - k) < vH := hf
      rw [highHolderStop_fight hlt hf, max_eq_right hkB.le, holderPlanPayoff_budget κ vH hky hyB,
        holderPlanPayoff_budget κ vH hkB.le le_rfl, ite_eq_left rfl]
      split_ifs
      · exact le_rfl
      · nlinarith
    · -- Conceding is worth `0`, and fighting to the budget is worth at most `0`.
      have hf' : vH ≤ κ * ((B : ℝ) - k) := not_lt.mp hf
      rw [highHolderStop_concede hlt hf, holderPlanPayoff_budget κ vH hky hyB,
        holderPlanPayoff_budget κ vH le_rfl hkB.le, ite_eq_right hkB.ne]
      split_ifs
      · simp only [sub_self, mul_zero, neg_zero]
        linarith
      · simp only [sub_self, mul_zero, neg_zero, neg_nonpos]
        exact mul_nonneg hκ hyk

end LeanInterp.SwarmCollusion
