import LeanInterp.SwarmCollusion.Attrition

/-!
# Withdrawal wars with private values (swarm collusion draft, Section 5.3)

In a **withdrawal war** two workers take turns undoing each other's change to the team's
submission. Each undo costs tool calls, and the war ends when one side **concedes**, that is,
stops undoing. `Attrition.lean` shows that when both sides know each other's values and budgets,
reasoning backward from the end stops the war after at most one move. The draft's runs show long
wars that end by concession before any budget runs out. Here each player knows only its own
value. The draft states no such model; this file adds it.

**The model.** Two players alternate as in `Attrition.lean`. The **holder** is the player whose
version currently stands, and the **mover** is the other one; the mover moves first. A move
replaces the holder's version and costs `κ`. A player's **plan** is the number of moves it is
willing to make before it concedes. A plan acts as a budget the player sets itself, so the war
between plans `x` and `y` is the budgeted war of `Attrition.lean`: the mover wins exactly when
`y < x`, and the move counts are `warMoves x y` (`moverPlanPayoff_eq`, `holderPlanPayoff_eq`).
The winner gets its **value** `v`, the payoff of winning. A player's **type** fixes its value;
the type is drawn from a finite law, and only the player knows it. Each type picks a plan of at
most `B` moves, the budget (`IsBayesNash`). Plans are fixed at the start and never revised.
`AttritionPerfectBayes.lean` lets players decide at every turn and checks every history.

**What we prove.**

* **Monotone concession.** Against any law of the opponent's plans, a player's expected payoff is
  `v · (win probability) − (expected cost)`, and the cost does not depend on `v`. So a
  higher-value player never picks a plan that wins less often (`mover_monotone_concession`,
  `holder_monotone_concession`). For the mover: if the higher-value type picks a shorter plan, both
  plans win equally often (`mover_shorter_plan_same_winProb`).
* **The longest plan invites escalation.** If every holder plan is at most `x` and the holder plans
  exactly `x` with positive probability, a mover whose value exceeds the cost of one move strictly
  prefers `x + 1` moves to `x` (`mover_escalates`). This suggests that a war that stops short of
  the budgets needs a deterrent: a high-value holder that plans more moves than any mover will
  match.
* **A two-move war that ends by concession.** Take two values `v_L ≤ κ` and `v_H`, with
  probability `π_L ∈ (0, 1)` on `v_L`, `κ > 0`, `κ ≤ π_L v_H` and a deterrent plan `Y` with
  `v_H ≤ Y κ ≤ B κ`. The low mover concedes at once and the high mover moves once; the low holder
  concedes at once and the high holder plans `Y` moves. This is a Bayes–Nash equilibrium
  (`twoType_isBayesNash`). With probability `(1 − π_L)²` the war lasts two moves. Each player
  makes at most one move, so neither exhausts a budget `B ≥ 2` (`twoType_long_war`,
  `twoType_budgets_slack`). After every history the plans stay optimal iff the deterrent is
  credible: `Y = B`, or `v_H ≤ κ (B − Y)` (`twoType_extendsToPerfectBayes_iff` in
  `AttritionPerfectBayesTwoType.lean`).
* In one numeric instance, a high holder that plans only one move breaks the equilibrium
  (`oneMoveHolder_not_isBayesNash`).

`AttritionPrivateBound.lean` proves that two moves is the most: every equilibrium war takes at
most two moves.

## Main declarations

* `moverPlanPayoff`, `holderPlanPayoff`, `moverPlanPayoff_eq`, `holderPlanPayoff_eq`.
* `moverExpectedPayoff`, `holderExpectedPayoff`, `moverWinProb`, `holderWinProb`, `moverCost`,
  `holderCost`, `moverExpectedPayoff_eq`, `holderExpectedPayoff_eq`.
* `winProb_le_of_single_crossing`, `mover_monotone_concession`, `holder_monotone_concession`,
  `moverWinProb_mono`, `mover_shorter_plan_same_winProb`, `mover_escalates`.
* `IsBayesNash`, `twoValues`, `twoProbs`, `moverPlans`, `holderPlans`, `twoType_isBayesNash`,
  `twoType_long_war`, `twoType_budgets_slack`, `privateWar_sanity`,
  `oneMoveHolder_not_isBayesNash`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### Payoffs of two plans -/

/-- The mover's payoff when it plans `x` moves, the holder plans `y`, a move costs `κ` and the
mover's value is `v`. The mover wins exactly when `y < x`, after `y + 1` moves of its own.
Otherwise it concedes after `x` moves. -/
noncomputable def moverPlanPayoff (κ v : ℝ) (x y : ℕ) : ℝ :=
  if y < x then v - κ * (y + 1) else -(κ * x)

/-- The holder's payoff when the mover plans `x` moves and the holder plans `y`. The holder wins
exactly when `x ≤ y`, after `x` moves of its own. Otherwise it concedes after `y` moves. -/
noncomputable def holderPlanPayoff (κ v : ℝ) (x y : ℕ) : ℝ :=
  if y < x then -(κ * y) else v - κ * x

/-- **Plans are self-set budgets.** The mover's payoff is its value if it wins the budgeted war
of `Attrition.lean` with budgets `x` and `y`, minus `κ` times its move count there. In
`warMoves x y`, the first entry `.1` is the mover's move count and `.2` the holder's. -/
theorem moverPlanPayoff_eq (κ v : ℝ) (x y : ℕ) :
    moverPlanPayoff κ v x y = (if moverWins x y then v else 0) - κ * (warMoves x y).1 := by
  rw [moverPlanPayoff, warMoves_eq]
  by_cases h : y < x
  · simp only [h, ↓reduceIte, (moverWins_iff x y).mpr h, Nat.cast_add, Nat.cast_one]
  · have hw : moverWins x y = false := by
      rw [← Bool.not_eq_true, moverWins_iff]; exact h
    simp only [h, ↓reduceIte, hw, Bool.false_eq_true, zero_sub]

/-- The holder's payoff in the same terms: its value if the mover loses, minus `κ` times the
holder's move count. -/
theorem holderPlanPayoff_eq (κ v : ℝ) (x y : ℕ) :
    holderPlanPayoff κ v x y = (if moverWins x y then 0 else v) - κ * (warMoves x y).2 := by
  rw [holderPlanPayoff, warMoves_eq]
  by_cases h : y < x
  · simp only [h, ↓reduceIte, (moverWins_iff x y).mpr h, zero_sub]
  · have hw : moverWins x y = false := by
      rw [← Bool.not_eq_true, moverWins_iff]; exact h
    simp only [h, ↓reduceIte, hw, Bool.false_eq_true]

/-! ### Expected payoffs against a law of plans -/

section Expected

variable {ι : Type*} [Fintype ι]

/-- The mover's expected payoff from plan `x`, when the holder's type `j` has probability `p j`
and plans `plan j` moves. -/
noncomputable def moverExpectedPayoff (κ v : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ j, p j * moverPlanPayoff κ v x (plan j)

/-- The holder's expected payoff from plan `y`, when the mover's type `i` has probability `p i`
and plans `plan i` moves. -/
noncomputable def holderExpectedPayoff (κ v : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (y : ℕ) : ℝ :=
  ∑ i, p i * holderPlanPayoff κ v (plan i) y

/-- The mover's win probability with plan `x`: the probability that the holder plans fewer
moves. -/
noncomputable def moverWinProb (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ j, p j * if plan j < x then 1 else 0

/-- The holder's win probability with plan `y`: the probability that the mover plans at most `y`
moves. -/
noncomputable def holderWinProb (p : ι → ℝ) (plan : ι → ℕ) (y : ℕ) : ℝ :=
  ∑ i, p i * if plan i ≤ y then 1 else 0

/-- The mover's expected cost with plan `x`. It does not depend on the mover's value. -/
noncomputable def moverCost (κ : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ j, p j * if plan j < x then κ * (plan j + 1) else κ * x

/-- The holder's expected cost with plan `y`. It does not depend on the holder's value. -/
noncomputable def holderCost (κ : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (y : ℕ) : ℝ :=
  ∑ i, p i * if y < plan i then κ * y else κ * plan i

/-- The mover's expected payoff is its value times its win probability, minus its cost. -/
theorem moverExpectedPayoff_eq (κ v : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) :
    moverExpectedPayoff κ v p plan x = v * moverWinProb p plan x - moverCost κ p plan x := by
  simp only [moverExpectedPayoff, moverWinProb, moverCost, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold moverPlanPayoff
  split_ifs <;> ring

/-- The holder's expected payoff is its value times its win probability, minus its cost. -/
theorem holderExpectedPayoff_eq (κ v : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (y : ℕ) :
    holderExpectedPayoff κ v p plan y = v * holderWinProb p plan y - holderCost κ p plan y := by
  simp only [holderExpectedPayoff, holderWinProb, holderCost, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold holderPlanPayoff
  by_cases h : y < plan i
  · simp only [h, ↓reduceIte, show ¬ plan i ≤ y by omega]
    ring
  · simp only [h, ↓reduceIte, show plan i ≤ y by omega]
    ring

end Expected

/-! ### Monotone concession -/

/-- **Single crossing.** Let a payoff be `v · W s − C s`, where `W s` is the win probability of
plan `s` and the cost `C` does not depend on the value `v`. If plan `s` is at least as good as
`s'` at value `v`, and `s'` is at least as good as `s` at a higher value `v' > v`, then
`W s ≤ W s'`: a higher value never prefers the plan that wins less often. -/
theorem winProb_le_of_single_crossing {W C : ℕ → ℝ} {v v' : ℝ} (hv : v < v') {s s' : ℕ}
    (hs : v * W s' - C s' ≤ v * W s - C s) (hs' : v' * W s - C s ≤ v' * W s' - C s') :
    W s ≤ W s' := by
  have hsum : (v' - v) * W s ≤ (v' - v) * W s' := by linarith
  exact le_of_mul_le_mul_left hsum (sub_pos.mpr hv)

section Concession

variable {ι : Type*} [Fintype ι]

/-- **Monotone concession for the mover.** Fix any law of the holder's plans. If plan `x` is at
least as good as `x'` for a mover of value `v`, and `x'` is at least as good as `x` for a mover
of higher value `v'`, then the higher value wins at least as often. -/
theorem mover_monotone_concession (κ : ℝ) (p : ι → ℝ) (plan : ι → ℕ) {v v' : ℝ} (hv : v < v')
    {x x' : ℕ} (hx : moverExpectedPayoff κ v p plan x' ≤ moverExpectedPayoff κ v p plan x)
    (hx' : moverExpectedPayoff κ v' p plan x ≤ moverExpectedPayoff κ v' p plan x') :
    moverWinProb p plan x ≤ moverWinProb p plan x' := by
  rw [moverExpectedPayoff_eq, moverExpectedPayoff_eq] at hx hx'
  exact winProb_le_of_single_crossing hv hx hx'

/-- **Monotone concession for the holder**, in the same form. -/
theorem holder_monotone_concession (κ : ℝ) (p : ι → ℝ) (plan : ι → ℕ) {v v' : ℝ} (hv : v < v')
    {y y' : ℕ} (hy : holderExpectedPayoff κ v p plan y' ≤ holderExpectedPayoff κ v p plan y)
    (hy' : holderExpectedPayoff κ v' p plan y ≤ holderExpectedPayoff κ v' p plan y') :
    holderWinProb p plan y ≤ holderWinProb p plan y' := by
  rw [holderExpectedPayoff_eq, holderExpectedPayoff_eq] at hy hy'
  exact winProb_le_of_single_crossing hv hy hy'

/-- A longer plan wins at least as often. -/
theorem moverWinProb_mono {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (plan : ι → ℕ) {x x' : ℕ}
    (hxx : x ≤ x') : moverWinProb p plan x ≤ moverWinProb p plan x' := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
  by_cases h : plan j < x
  · simp only [h, show plan j < x' by omega, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- **A higher value concedes earlier only without changing its win probability.** Under the
hypotheses of `mover_monotone_concession`, if the higher value's plan `x'` is shorter than `x`,
both plans win with the same probability. -/
theorem mover_shorter_plan_same_winProb (κ : ℝ) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (plan : ι → ℕ) {v v' : ℝ} (hv : v < v') {x x' : ℕ}
    (hx : moverExpectedPayoff κ v p plan x' ≤ moverExpectedPayoff κ v p plan x)
    (hx' : moverExpectedPayoff κ v' p plan x ≤ moverExpectedPayoff κ v' p plan x') (hlt : x' < x) :
    moverWinProb p plan x' = moverWinProb p plan x :=
  le_antisymm (moverWinProb_mono hp plan hlt.le) (mover_monotone_concession κ p plan hv hx hx')

/-- **The top plan invites escalation.** If every holder plan is at most `x`, the holder plans
exactly `x` with positive probability, the probabilities are nonnegative and the mover's value
exceeds the cost of a move, then planning `x + 1` moves is strictly better than planning `x`. -/
theorem mover_escalates {κ v : ℝ} (hv : κ < v) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    {plan : ι → ℕ} {x : ℕ} (htop : ∀ j, plan j ≤ x) {j₀ : ι} (hj₀ : plan j₀ = x)
    (hpj₀ : 0 < p j₀) :
    moverExpectedPayoff κ v p plan x < moverExpectedPayoff κ v p plan (x + 1) := by
  -- Each term gains `v − κ` where the holder plans `x`, and nothing elsewhere.
  have hterm : ∀ j, p j * moverPlanPayoff κ v (x + 1) (plan j) =
      p j * moverPlanPayoff κ v x (plan j) + p j * (if plan j = x then v - κ else 0) := by
    intro j
    unfold moverPlanPayoff
    by_cases hj : plan j = x
    · simp only [hj, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      ring
    · have hlt : plan j < x := lt_of_le_of_ne (htop j) hj
      simp only [hlt, Nat.lt_succ_of_lt hlt, hj, ↓reduceIte, mul_zero, add_zero]
  have hgain : 0 < ∑ j, p j * (if plan j = x then v - κ else 0) := by
    refine sum_pos' (fun j _ => mul_nonneg (hp j) ?_) ⟨j₀, mem_univ j₀, ?_⟩
    · split_ifs <;> linarith
    · simp only [hj₀, ↓reduceIte]
      exact mul_pos hpj₀ (by linarith)
  simp only [moverExpectedPayoff, hterm, sum_add_distrib]
  linarith

end Concession

/-! ### Bayes–Nash equilibrium of the plan game -/

section Equilibrium

variable {ι : Type*} [Fintype ι]

/-- A **Bayes–Nash equilibrium** of the war with private values. Both players draw their types
independently from one law: type `i` has weight `prob i` and value `value i`. The definition
does not require the weights to be nonnegative or to sum to one; theorems that need this assume
it. A mover of type `i` plans `planM i` moves and a holder of type `j` plans `planH j` moves, each
at most the budget `B`. No type of either player gains from another plan within the budget,
given the law of the other player's type. -/
def IsBayesNash (κ : ℝ) (B : ℕ) (value prob : ι → ℝ) (planM planH : ι → ℕ) : Prop :=
  (∀ i, planM i ≤ B ∧
    ∀ x ≤ B, moverExpectedPayoff κ (value i) prob planH x ≤
      moverExpectedPayoff κ (value i) prob planH (planM i)) ∧
  (∀ j, planH j ≤ B ∧
    ∀ y ≤ B, holderExpectedPayoff κ (value j) prob planM y ≤
      holderExpectedPayoff κ (value j) prob planM (planH j))

end Equilibrium

/-- The two values `v_L` (low) and `v_H` (high), as the pair `![v_L, v_H]`. Index `0` is the low
type and index `1` the high type, here and in the definitions below. -/
def twoValues (vL vH : ℝ) : Fin 2 → ℝ := ![vL, vH]

/-- The probabilities `π_L` of the low value and `1 − π_L` of the high value. -/
noncomputable def twoProbs (πL : ℝ) : Fin 2 → ℝ := ![πL, 1 - πL]

/-- The mover's plans: the low type concedes at once, the high type moves once. -/
def moverPlans : Fin 2 → ℕ := ![0, 1]

/-- The holder's plans: the low type concedes at once, the high type plans `Y` moves. -/
def holderPlans (Y : ℕ) : Fin 2 → ℕ := ![0, Y]

/-- The low mover plans no move. -/
theorem moverPlans_zero : moverPlans 0 = 0 := rfl

/-- The high mover plans one move. -/
theorem moverPlans_one : moverPlans 1 = 1 := rfl

/-- The low holder plans no move. -/
theorem holderPlans_zero (Y : ℕ) : holderPlans Y 0 = 0 := rfl

/-- The high holder plans `Y` moves. -/
theorem holderPlans_one (Y : ℕ) : holderPlans Y 1 = Y := rfl

/-- The mover's expected payoff against the two-type holder with deterrent `Y`: `0` for
plan `0`, `π_L (v − κ) − (1 − π_L) κ x` for `1 ≤ x ≤ Y`, and
`π_L (v − κ) + (1 − π_L)(v − κ (Y + 1))` for `x > Y`. -/
theorem moverExpectedPayoff_twoType (κ v πL : ℝ) (Y x : ℕ) :
    moverExpectedPayoff κ v (twoProbs πL) (holderPlans Y) x =
      if x = 0 then 0
      else if x ≤ Y then πL * (v - κ) - (1 - πL) * (κ * x)
      else πL * (v - κ) + (1 - πL) * (v - κ * (Y + 1)) := by
  simp only [moverExpectedPayoff, Fin.sum_univ_two, twoProbs, holderPlans, Matrix.cons_val_zero,
    Matrix.cons_val_one, moverPlanPayoff]
  by_cases hx0 : x = 0
  · simp only [hx0, lt_irrefl, Nat.not_lt_zero, ↓reduceIte, CharP.cast_eq_zero, mul_zero,
      neg_zero, add_zero]
  by_cases hxY : x ≤ Y
  · simp only [hx0, hxY, Nat.pos_of_ne_zero hx0, show ¬ Y < x by omega, ↓reduceIte,
      CharP.cast_eq_zero, zero_add, mul_one]
    ring
  · simp only [hx0, hxY, Nat.pos_of_ne_zero hx0, show Y < x by omega, ↓reduceIte,
      CharP.cast_eq_zero, zero_add, mul_one]

/-- The holder's expected payoff against the two-type mover: `π_L v` for plan `0` and
`v − (1 − π_L) κ` for any plan of at least one move. -/
theorem holderExpectedPayoff_twoType (κ v πL : ℝ) (y : ℕ) :
    holderExpectedPayoff κ v (twoProbs πL) moverPlans y =
      if y = 0 then πL * v else v - (1 - πL) * κ := by
  simp only [holderExpectedPayoff, Fin.sum_univ_two, twoProbs, moverPlans, Matrix.cons_val_zero,
    Matrix.cons_val_one, holderPlanPayoff]
  by_cases hy0 : y = 0
  · simp only [hy0, lt_irrefl, zero_lt_one, ↓reduceIte, CharP.cast_eq_zero, mul_zero, sub_zero,
      neg_zero, add_zero]
  · simp only [hy0, Nat.not_lt_zero, show ¬ y < 1 by omega, ↓reduceIte, CharP.cast_eq_zero,
      mul_zero, sub_zero, Nat.cast_one, mul_one]
    ring

/-- **A two-type equilibrium with a deterrent.** Let `κ > 0`, `0 < π_L < 1`, `v_L ≤ κ`,
`κ ≤ π_L v_H`, and let the high holder's plan `Y` satisfy `v_H ≤ Y κ` and `Y ≤ B`. Then the
mover's plans `(0, 1)` and the holder's plans `(0, Y)`, low type first, are a Bayes–Nash
equilibrium. -/
theorem twoType_isBayesNash {κ vL vH πL : ℝ} {Y B : ℕ} (hκ : 0 < κ) (hπ0 : 0 < πL)
    (hπ1 : πL < 1) (hvL : vL ≤ κ) (hvH : κ ≤ πL * vH) (hY : vH ≤ Y * κ) (hYB : Y ≤ B) :
    IsBayesNash κ B (twoValues vL vH) (twoProbs πL) moverPlans (holderPlans Y) := by
  have hvH0 : 0 < vH := pos_of_mul_pos_right (hκ.trans_le hvH) hπ0.le
  have hκvH : κ ≤ vH := hvH.trans (by nlinarith)
  -- The high holder's plan is at least one move.
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) < Y := pos_of_mul_pos_left (hvH0.trans_le hY) hκ.le
    exact_mod_cast this
  have hπH : 0 < 1 - πL := by linarith
  have hB1 : 1 ≤ B := hY1.trans hYB
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  simp only [IsBayesNash, Fin.forall_fin_two, twoValues, Matrix.cons_val_zero,
    Matrix.cons_val_one, moverPlans_zero, moverPlans_one, holderPlans_zero, holderPlans_one,
    moverExpectedPayoff_twoType, holderExpectedPayoff_twoType]
  refine ⟨⟨⟨Nat.zero_le B, fun x _ => ?_⟩, ⟨hB1, fun x _ => ?_⟩⟩,
    ⟨⟨Nat.zero_le B, fun y _ => ?_⟩, ⟨hYB, fun y _ => ?_⟩⟩⟩
  · -- The low mover: conceding at once is best, since `π_L (v_L − κ) ≤ 0` and every move costs.
    split_ifs with h0 hxY
    · exact le_rfl
    · nlinarith [mul_nonneg hπH.le (mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) x)),
        mul_le_mul_of_nonneg_left hvL hπ0.le]
    · have hx : (Y : ℝ) + 1 ≤ x := by exact_mod_cast (show Y + 1 ≤ x by omega)
      nlinarith
  · -- The high mover: one move is best. It beats conceding since `κ ≤ π_L v_H`, beats longer
    -- plans up to `Y` since they only cost more, and beats outlasting `Y` since `v_H ≤ Y κ`.
    simp only [one_ne_zero, hY1, ↓reduceIte, Nat.cast_one, mul_one]
    split_ifs with h0 hxY
    · nlinarith
    · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
      nlinarith [mul_le_mul_of_nonneg_left hx1 (mul_nonneg hπH.le hκ.le)]
    · nlinarith
  · -- The low holder: conceding at once is best, since `v_L ≤ κ`.
    split_ifs <;> nlinarith
  · -- The high holder: any plan of at least one move is best, since `κ ≤ v_H`.
    simp only [show Y ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> nlinarith

/-- The war between the plans of the two-type equilibrium: the low mover makes no move, the high
mover beats a low holder in one move, and against a high holder each side moves once. -/
theorem warMoves_twoType {Y : ℕ} (hY1 : 1 ≤ Y) :
    warMoves 0 0 = (0, 0) ∧ warMoves 0 Y = (0, 0) ∧ warMoves 1 0 = (1, 0) ∧
      warMoves 1 Y = (1, 1) := by
  simp only [warMoves_eq, lt_irrefl, Nat.not_lt_zero, zero_lt_one, show ¬ Y < 1 by omega,
    ↓reduceIte, zero_add, and_self]

/-- **The war lasts two moves with probability `(1 − π_L)²`.** In the two-type equilibrium, the
probability that the two players' plans produce a war of more than one move is the probability
that both values are high. -/
theorem twoType_long_war (πL : ℝ) {Y : ℕ} (hY1 : 1 ≤ Y) :
    ∑ i, ∑ j, twoProbs πL i * twoProbs πL j *
        (if 1 < (warMoves (moverPlans i) (holderPlans Y j)).1 +
          (warMoves (moverPlans i) (holderPlans Y j)).2 then 1 else 0) = (1 - πL) ^ 2 := by
  obtain ⟨h00, h0Y, h10, h1Y⟩ := warMoves_twoType hY1
  simp only [Fin.sum_univ_two, twoProbs, moverPlans_zero, moverPlans_one, holderPlans_zero,
    holderPlans_one, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h0Y, h10, h1Y, Nat.add_zero,
    lt_irrefl, Nat.not_lt_zero, Nat.one_lt_two, Nat.reduceAdd, ↓reduceIte, mul_zero, mul_one,
    zero_add]
  ring

/-- **Every war ends with budget to spare.** In the two-type equilibrium, each player makes at
most one move in every pairing of types, so with a budget `B ≥ 2` no player exhausts it. -/
theorem twoType_budgets_slack {Y B : ℕ} (hY1 : 1 ≤ Y) (hB : 2 ≤ B) (i j : Fin 2) :
    (warMoves (moverPlans i) (holderPlans Y j)).1 < B ∧
      (warMoves (moverPlans i) (holderPlans Y j)).2 < B := by
  obtain ⟨h00, h0Y, h10, h1Y⟩ := warMoves_twoType hY1
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, moverPlans_zero, moverPlans_one, holderPlans_zero,
      holderPlans_one, h00, h0Y, h10, h1Y] <;> omega

/-- **Sanity for the private-value war.** Values `1/2` and `5/2` with probability `1/2` each, a
move costs `1`, the high holder plans `3` moves and the budget is `4`. Every hypothesis of
`twoType_isBayesNash` holds, so the plans are an equilibrium. The war lasts two moves with
probability `1/4`, and no player exhausts its budget. The plans are no perfect Bayesian
equilibrium, since `v_H > κ (B − Y)` (`privateWar_sanity_not_perfectBayes`). -/
theorem privateWar_sanity :
    IsBayesNash 1 4 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans (holderPlans 3) ∧
      ∑ i, ∑ j, twoProbs (1 / 2) i * twoProbs (1 / 2) j *
        (if 1 < (warMoves (moverPlans i) (holderPlans 3 j)).1 +
          (warMoves (moverPlans i) (holderPlans 3 j)).2 then 1 else 0) = 1 / 4 ∧
      ∀ i j, (warMoves (moverPlans i) (holderPlans 3 j)).1 < 4 ∧
        (warMoves (moverPlans i) (holderPlans 3 j)).2 < 4 := by
  refine ⟨twoType_isBayesNash (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), ?_, twoType_budgets_slack (by norm_num)
    (by norm_num)⟩
  rw [twoType_long_war _ (by norm_num)]
  norm_num

/-- **Without a deterrent the two-move war unravels.** In the instance of `privateWar_sanity`, a
high holder that plans only one move breaks the equilibrium: the high mover then gains by
planning two moves, by `mover_escalates`. -/
theorem oneMoveHolder_not_isBayesNash :
    ¬ IsBayesNash 1 4 (twoValues (1 / 2) (5 / 2)) (twoProbs (1 / 2)) moverPlans
      (holderPlans 1) := by
  intro h
  have hbest := (h.1 1).2 2 (by norm_num)
  have hesc := mover_escalates (κ := 1) (v := 5 / 2) (by norm_num) (p := twoProbs (1 / 2))
    (fun j => by fin_cases j <;> norm_num [twoProbs]) (plan := holderPlans 1) (x := 1)
    (fun j => by fin_cases j <;> simp [holderPlans]) (j₀ := 1) (by simp [holderPlans])
    (by norm_num [twoProbs])
  simp only [twoValues, moverPlans, Matrix.cons_val_one, Matrix.cons_val_zero] at hbest
  linarith

end LeanInterp.SwarmCollusion
