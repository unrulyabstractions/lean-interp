import LeanInterp.SwarmCollusion.AttritionPrivateBound

/-!
# Perfect Bayesian equilibrium of the withdrawal war (swarm collusion draft, Section 5.3)

`AttritionPrivate.lean` solves the war with private values in the normal form: each type picks a
plan at the start and never revises it. That check misses one thing. A plan may tell a player to
do something absurd after a history that the plans themselves never produce. Here we let players
decide at every turn and require their choices to stay optimal after every history. The draft
states no such model; this file adds it.

**The game tree.** Two players alternate as in `AttritionPrivate.lean`. Every history is a run of
moves, so it is fixed by its length. A player's **node** `k` is its turn after it has made `k`
moves. At the mover's node `k` both players have made `k` moves; at the holder's node `k` the
mover has made `k + 1`. A pure strategy of one type is a **stopping rule** `stop`: at its node
`k` the type will move on through node `stop k − 1` and concede at node `stop k`
(`IsStopRule`). A player that has made `B` moves must concede.

**Beliefs.** Each player holds a **belief** about the other's type at each of its nodes. The
belief starts at the prior and follows Bayes' rule after every move that has positive weight
under the current belief (`BayesUpdate`). After a move of weight zero the belief is free. Types
are independent, so a player's own moves tell it nothing about the other's type, and its belief
depends only on the node.

**Perfect Bayesian equilibrium.** At every node, after any history, each type's stopping rule
gives the best continuation payoff given its belief and the other player's rules
(`IsPerfectBayes`). This follows the perfect Bayesian equilibrium of Fudenberg and Tirole (1991)
for games with observed actions and independent types, restricted to pure strategies.

**What we prove.**

* **Every perfect Bayesian equilibrium is a Bayes–Nash equilibrium of the plan game**, with each
  type's plan its stopping node from the start (`IsPerfectBayes.isBayesNash`). So the two-move
  bound of `AttritionPrivateBound.lean` holds for every perfect Bayesian equilibrium
  (`perfectBayes_war_le_two`).
* **A deterrent must be credible.** A holder type of value `w` concedes at its node `k < B` only if
  `w ≤ κ (B − k)` (`IsPerfectBayes.holder_value_le_of_concede`). Otherwise it can outlast every
  mover by fighting to the budget.
* A type whose value is at most `κ` loses nothing by conceding at once, whatever it believes
  (`mover_concede_optimal`, `holder_concede_optimal`).

`AttritionPerfectBayesTwoType.lean` applies these to the two-type equilibrium.

## Main declarations

* `IsStopRule`, `IsStopRule.stop_le_budget`, `IsStopRule.stop_eq_of_le`.
* `IsBelief`, `moveMass`, `BayesUpdate`, `moverContPayoff`, `holderContPayoff`.
* `IsPerfectBayes`, `ExtendsToPerfectBayes`.
* `IsPerfectBayes.isBayesNash`, `ExtendsToPerfectBayes.isBayesNash`, `perfectBayes_war_le_two`.
* `IsPerfectBayes.holder_value_le_of_concede`, `mover_concede_optimal`, `holder_concede_optimal`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### Strategies as stopping rules -/

/-- A **stopping rule** is a pure strategy of one type, written by where it concedes. If the
type reaches its node `k` (its turn after `k` of its own moves), it moves at nodes
`k, …, stop k − 1` and concedes at node `stop k`. Three conditions make this a strategy: the rule
never points back (`k ≤ stop k`); a type that has made `B` moves must concede; and a type that
moves at node `k` goes on with its rule from node `k + 1`. -/
def IsStopRule (B : ℕ) (stop : ℕ → ℕ) : Prop :=
  ∀ k, k ≤ stop k ∧ (B ≤ k → stop k = k) ∧ (stop k = k ∨ stop k = stop (k + 1))

/-- A stopping rule never asks for more than `B` moves. -/
theorem IsStopRule.stop_le_budget {B : ℕ} {stop : ℕ → ℕ} (h : IsStopRule B stop) {k : ℕ}
    (hk : k ≤ B) : stop k ≤ B := by
  obtain ⟨d, hd⟩ : ∃ d, B = k + d := ⟨B - k, by omega⟩
  induction d generalizing k with
  | zero => rw [(h k).2.1 (by omega)]; exact hk
  | succ d ih =>
    rcases (h k).2.2 with hs | hs
    · omega
    · rw [hs]
      exact ih (by omega) (by omega)

/-- Along its own run a type keeps its stopping node: if it reaches node `j` on the way from node
`k` to its stop, it stops where it planned at `k`. -/
theorem IsStopRule.stop_eq_of_le {B : ℕ} {stop : ℕ → ℕ} (h : IsStopRule B stop) {k j : ℕ}
    (hkj : k ≤ j) (hj : j ≤ stop k) : stop j = stop k := by
  obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    rcases (h (k + d)).2.2 with hs | hs
    · omega
    · rw [show k + (d + 1) = k + d + 1 by omega, ← hs, hprev]

/-! ### Beliefs and Bayes' rule -/

section Beliefs

variable {ι : Type*} [Fintype ι]

/-- A **belief** about the other player's type: nonnegative weights that sum to one. -/
def IsBelief (μ : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1

/-- The weight that belief `μ` puts on the other player moving at its node `k`, when its type `j`
follows the stopping rule `stop j`. Type `j` moves at node `k` iff `k < stop j k`. -/
noncomputable def moveMass (μ : ι → ℝ) (stop : ι → ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ j, μ j * if k < stop j k then 1 else 0

/-- **Bayes' rule after a move.** Belief `μ'` is the update of `μ` after the other player moves
at its node `k`, whenever that move has positive weight under `μ`. After a move of weight zero
the rule says nothing, and `μ'` is free. -/
def BayesUpdate (μ μ' : ι → ℝ) (stop : ι → ℕ → ℕ) (k : ℕ) : Prop :=
  0 < moveMass μ stop k → ∀ j, μ' j * moveMass μ stop k = μ j * if k < stop j k then 1 else 0

/-- After a move of weight zero, any belief is a Bayes update. -/
theorem bayesUpdate_of_moveMass_eq_zero {μ μ' : ι → ℝ} {stop : ι → ℕ → ℕ} {k : ℕ}
    (h : moveMass μ stop k = 0) : BayesUpdate μ μ' stop k := fun hpos =>
  absurd hpos (by rw [h]; exact lt_irrefl 0)

/-- Move weights are nonnegative under nonnegative weights. -/
theorem moveMass_nonneg {μ : ι → ℝ} (hμ : ∀ j, 0 ≤ μ j) (stop : ι → ℕ → ℕ) (k : ℕ) :
    0 ≤ moveMass μ stop k :=
  sum_nonneg fun j _ => mul_nonneg (hμ j) (by split_ifs <;> norm_num)

end Beliefs

/-! ### Continuation payoffs -/

section Continuation

variable {ι : Type*} [Fintype ι]

/-- The mover's **continuation payoff** at its node `k`, if it will concede at node `x ≥ k`,
believes `μ` about the holder, and holder type `j` follows the stopping rule `τ j`. Moves already
made are sunk. The holder also stands at its node `k` next, so it will concede at node `τ j k`.
The war from here is the plan game with plans `x − k` and `τ j k − k`. -/
noncomputable def moverContPayoff (κ v : ℝ) (μ : ι → ℝ) (τ : ι → ℕ → ℕ) (k x : ℕ) : ℝ :=
  moverExpectedPayoff κ v μ (fun j => τ j k - k) (x - k)

/-- The holder's **continuation payoff** at its node `k`, where the mover has made `k + 1` moves,
if the holder will concede at node `y ≥ k`. Mover type `i` acts next at its node `k + 1` and will
concede at node `σ i (k + 1)`. The war from here is the plan game in which the mover's plan
counts its last move and the ones still to come, `σ i (k + 1) − k`, and the holder's plan is
`y − k`. -/
noncomputable def holderContPayoff (κ w : ℝ) (μ : ι → ℝ) (σ : ι → ℕ → ℕ) (k y : ℕ) : ℝ :=
  holderExpectedPayoff κ w μ (fun i => σ i (k + 1) - k) (y - k)

/-- Conceding at once is worth nothing to the mover. -/
theorem moverExpectedPayoff_zero (κ v : ℝ) (μ : ι → ℝ) (plan : ι → ℕ) :
    moverExpectedPayoff κ v μ plan 0 = 0 := by
  simp only [moverExpectedPayoff, moverPlanPayoff, Nat.not_lt_zero, ↓reduceIte,
    CharP.cast_eq_zero, mul_zero, neg_zero, sum_const_zero]

/-- Conceding at once is worth nothing to the holder, if every mover plan has a move. -/
theorem holderExpectedPayoff_zero {κ w : ℝ} {μ : ι → ℝ} {plan : ι → ℕ}
    (hplan : ∀ i, 1 ≤ plan i) : holderExpectedPayoff κ w μ plan 0 = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp only [holderPlanPayoff, show 0 < plan i from hplan i, ↓reduceIte, CharP.cast_eq_zero,
    mul_zero, neg_zero]

/-- A mover whose value is at most `κ` never expects a positive payoff: a win costs at least
one move. -/
theorem moverExpectedPayoff_nonpos {κ v : ℝ} (hv : v ≤ κ) (hκ : 0 ≤ κ) {μ : ι → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (plan : ι → ℕ) (x : ℕ) : moverExpectedPayoff κ v μ plan x ≤ 0 := by
  refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hμ j) ?_
  unfold moverPlanPayoff
  split_ifs
  · nlinarith [Nat.cast_nonneg (α := ℝ) (plan j)]
  · nlinarith [Nat.cast_nonneg (α := ℝ) x]

/-- A holder whose value is at most `κ` never expects a positive payoff, if every mover plan has
a move: a win costs at least one answer. -/
theorem holderExpectedPayoff_nonpos {κ w : ℝ} (hw : w ≤ κ) (hκ : 0 ≤ κ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {plan : ι → ℕ} (hplan : ∀ i, 1 ≤ plan i) (y : ℕ) :
    holderExpectedPayoff κ w μ plan y ≤ 0 := by
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hμ i) ?_
  have h1 : (1 : ℝ) ≤ plan i := by exact_mod_cast hplan i
  unfold holderPlanPayoff
  split_ifs
  · nlinarith [Nat.cast_nonneg (α := ℝ) y]
  · nlinarith

/-- **A low mover may always concede.** If the mover's value is at most `κ`, conceding at its
node `k` is a best continuation under any nonnegative belief. -/
theorem mover_concede_optimal {κ v : ℝ} (hv : v ≤ κ) (hκ : 0 ≤ κ) {μ : ι → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (τ : ι → ℕ → ℕ) (k x : ℕ) :
    moverContPayoff κ v μ τ k x ≤ moverContPayoff κ v μ τ k k := by
  rw [moverContPayoff, moverContPayoff, Nat.sub_self, moverExpectedPayoff_zero]
  exact moverExpectedPayoff_nonpos hv hκ hμ _ _

/-- **A low holder may always concede.** If the holder's value is at most `κ` and the mover's
rules are stopping rules, conceding at its node `k` is a best continuation under any nonnegative
belief. -/
theorem holder_concede_optimal {κ w : ℝ} (hw : w ≤ κ) (hκ : 0 ≤ κ) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {B : ℕ} {σ : ι → ℕ → ℕ} (hσ : ∀ i, IsStopRule B (σ i)) (k y : ℕ) :
    holderContPayoff κ w μ σ k y ≤ holderContPayoff κ w μ σ k k := by
  have hplan : ∀ i, 1 ≤ σ i (k + 1) - k := fun i => by have := (hσ i (k + 1)).1; omega
  rw [holderContPayoff, holderContPayoff, Nat.sub_self, holderExpectedPayoff_zero hplan]
  exact holderExpectedPayoff_nonpos hw hκ hμ hplan _

end Continuation

/-! ### Perfect Bayesian equilibrium -/

section Equilibrium

variable {ι : Type*} [Fintype ι]

/-- A **perfect Bayesian equilibrium** of the war with private values. Both players draw their
types independently from one law: type `i` has weight `prob i` and value `value i`. Mover type `i`
follows the stopping rule `σ i` and holder type `j` follows `τ j`. At its node `k` the mover
believes `μM k` about the holder, and the holder believes `μH k` about the mover. -/
structure IsPerfectBayes (κ : ℝ) (B : ℕ) (value prob : ι → ℝ) (σ τ : ι → ℕ → ℕ)
    (μM μH : ℕ → ι → ℝ) : Prop where
  /-- Every mover type follows a stopping rule within the budget. -/
  mover_rule : ∀ i, IsStopRule B (σ i)
  /-- Every holder type follows a stopping rule within the budget. -/
  holder_rule : ∀ j, IsStopRule B (τ j)
  /-- The mover's belief at each node is a probability law. -/
  mover_belief : ∀ k, IsBelief (μM k)
  /-- The holder's belief at each node is a probability law. -/
  holder_belief : ∀ k, IsBelief (μH k)
  /-- At the start the mover believes the prior. -/
  mover_prior : μM 0 = prob
  /-- The holder's first belief is the prior updated on the mover's first move. -/
  holder_first : BayesUpdate prob (μH 0) σ 0
  /-- The mover updates on each holder move by Bayes' rule where it can. -/
  mover_update : ∀ k, BayesUpdate (μM k) (μM (k + 1)) τ k
  /-- The holder updates on each later mover move by Bayes' rule where it can. -/
  holder_update : ∀ k, BayesUpdate (μH k) (μH (k + 1)) σ (k + 1)
  /-- At every node, every mover type's rule is a best continuation within the budget. -/
  mover_rational : ∀ i k x, k ≤ x → x ≤ B →
    moverContPayoff κ (value i) (μM k) τ k x ≤ moverContPayoff κ (value i) (μM k) τ k (σ i k)
  /-- At every node, every holder type's rule is a best continuation within the budget. -/
  holder_rational : ∀ j k y, k ≤ y → y ≤ B →
    holderContPayoff κ (value j) (μH k) σ k y ≤ holderContPayoff κ (value j) (μH k) σ k (τ j k)

/-- The plans `planM` and `planH` **extend to a perfect Bayesian equilibrium** if some stopping
rules and beliefs form one, and each type's stopping node from the start is its plan. -/
def ExtendsToPerfectBayes (κ : ℝ) (B : ℕ) (value prob : ι → ℝ) (planM planH : ι → ℕ) : Prop :=
  ∃ (σ τ : ι → ℕ → ℕ) (μM μH : ℕ → ι → ℝ), IsPerfectBayes κ B value prob σ τ μM μH ∧
    (∀ i, σ i 0 = planM i) ∧ ∀ j, τ j 0 = planH j

variable {κ : ℝ} {B : ℕ} {value prob : ι → ℝ} {σ τ : ι → ℕ → ℕ} {μM μH : ℕ → ι → ℝ}

/-- In a perfect Bayesian equilibrium the type weights are nonnegative, since the mover's first
belief is the prior. -/
theorem IsPerfectBayes.prob_nonneg (h : IsPerfectBayes κ B value prob σ τ μM μH) (i : ι) :
    0 ≤ prob i :=
  h.mover_prior ▸ (h.mover_belief 0).1 i

/-- **The holder's ex-ante payoff splits.** Mover types that concede at once hand the holder its
value whatever it plans. The others reach the holder's node `0`, where a mover type that moved
keeps its stopping node. -/
theorem IsPerfectBayes.holderExpectedPayoff_split (h : IsPerfectBayes κ B value prob σ τ μM μH)
    (w : ℝ) (y : ℕ) :
    holderExpectedPayoff κ w prob (fun i => σ i 0) y =
      (∑ i, prob i * if σ i 0 = 0 then w else 0) +
        ∑ i, (prob i * if 0 < σ i 0 then 1 else 0) * holderPlanPayoff κ w (σ i 1) y := by
  rw [holderExpectedPayoff, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h0 : σ i 0 = 0
  · simp only [h0, holderPlanPayoff, Nat.not_lt_zero, lt_irrefl, ↓reduceIte, CharP.cast_eq_zero,
      mul_zero, sub_zero, zero_mul, add_zero]
  · have h1 : σ i 0 = σ i 1 := ((h.mover_rule i 0).2.2).resolve_left h0
    rw [ite_eq_right h0, ite_eq_left (Nat.pos_of_ne_zero h0), h1]
    ring

/-- **The holder's plan is optimal from the start.** In a perfect Bayesian equilibrium, no
holder type gains ex ante from another plan within the budget. If some mover type moves, the
holder's ex-ante payoff is a positive multiple of its continuation payoff at its first node, plus
a constant. Otherwise the holder's plan does not matter. -/
theorem IsPerfectBayes.holder_plan_optimal (h : IsPerfectBayes κ B value prob σ τ μM μH) (j : ι)
    {y : ℕ} (hy : y ≤ B) :
    holderExpectedPayoff κ (value j) prob (fun i => σ i 0) y ≤
      holderExpectedPayoff κ (value j) prob (fun i => σ i 0) (τ j 0) := by
  rw [h.holderExpectedPayoff_split, h.holderExpectedPayoff_split]
  refine add_le_add le_rfl ?_
  have hM := moveMass_nonneg h.prob_nonneg σ 0
  rcases hM.eq_or_lt with hM0 | hMpos
  · -- No mover type of positive weight moves, so both sums vanish.
    have hzero : ∀ i, (prob i * if 0 < σ i 0 then (1 : ℝ) else 0) = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h.prob_nonneg i)
        (by split_ifs <;> norm_num))).mp hM0.symm i (mem_univ i)
    simp only [hzero, zero_mul, sum_const_zero, le_refl]
  · -- Bayes' rule turns each weight into the holder's first belief times the move weight.
    have hbayes := h.holder_first hMpos
    have hsum : ∀ y' : ℕ, ∑ i, (prob i * if 0 < σ i 0 then 1 else 0) *
        holderPlanPayoff κ (value j) (σ i 1) y' =
          moveMass prob σ 0 * holderContPayoff κ (value j) (μH 0) σ 0 y' := by
      intro y'
      simp only [holderContPayoff, holderExpectedPayoff, zero_add, Nat.sub_zero, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hbayes i]
      ring
    rw [hsum, hsum]
    exact mul_le_mul_of_nonneg_left (h.holder_rational j 0 y (Nat.zero_le y) hy) hMpos.le

/-- **Every perfect Bayesian equilibrium is a Bayes–Nash equilibrium of the plan game.** Each
type's plan is its stopping node from the start. The mover's condition at its first node is the
Bayes–Nash condition itself. The holder's condition follows from `holder_plan_optimal`. -/
theorem IsPerfectBayes.isBayesNash (h : IsPerfectBayes κ B value prob σ τ μM μH) :
    IsBayesNash κ B value prob (fun i => σ i 0) (fun j => τ j 0) := by
  refine ⟨fun i => ⟨(h.mover_rule i).stop_le_budget (Nat.zero_le B), fun x hx => ?_⟩,
    fun j => ⟨(h.holder_rule j).stop_le_budget (Nat.zero_le B), fun y hy =>
      h.holder_plan_optimal j hy⟩⟩
  have hroot := h.mover_rational i 0 x (Nat.zero_le x) hx
  simpa only [moverContPayoff, h.mover_prior, Nat.sub_zero] using hroot

/-- Plans that extend to a perfect Bayesian equilibrium are a Bayes–Nash equilibrium. -/
theorem ExtendsToPerfectBayes.isBayesNash {planM planH : ι → ℕ}
    (h : ExtendsToPerfectBayes κ B value prob planM planH) :
    IsBayesNash κ B value prob planM planH := by
  obtain ⟨σ, τ, μM, μH, hpbe, hσ, hτ⟩ := h
  have hplanM : planM = fun i => σ i 0 := funext fun i => (hσ i).symm
  have hplanH : planH = fun j => τ j 0 := funext fun j => (hτ j).symm
  rw [hplanM, hplanH]
  exact hpbe.isBayesNash

/-- **Perfect Bayesian wars take at most two moves.** In a perfect Bayesian equilibrium with a
positive cost per move, a war between a mover type and a holder type of positive weight takes at
most two moves. This is `bayesNash_war_le_two` through `IsPerfectBayes.isBayesNash`. -/
theorem perfectBayes_war_le_two (hκ : 0 < κ) (h : IsPerfectBayes κ B value prob σ τ μM μH)
    {i j : ι} (hi : 0 < prob i) (hj : 0 < prob j) :
    (warMoves (σ i 0) (τ j 0)).1 + (warMoves (σ i 0) (τ j 0)).2 ≤ 2 :=
  bayesNash_war_le_two hκ h.prob_nonneg h.isBayesNash hi hj

/-- **A deterrent must be credible.** In a perfect Bayesian equilibrium with `κ ≥ 0`, a holder type
of value `w` that concedes at its node `k < B` has `w ≤ κ (B − k)`. Every mover concedes by its
node `B`, so fighting to the budget wins against every mover at a cost of at most `κ (B − k)`. -/
theorem IsPerfectBayes.holder_value_le_of_concede (h : IsPerfectBayes κ B value prob σ τ μM μH)
    (hκ : 0 ≤ κ) {j : ι} {k : ℕ} (hkB : k < B) (hstop : τ j k = k) :
    value j ≤ κ * ((B : ℝ) - k) := by
  have hplan : ∀ i, 1 ≤ σ i (k + 1) - k := fun i => by
    have := ((h.mover_rule i) (k + 1)).1; omega
  have hr := h.holder_rational j k B hkB.le le_rfl
  rw [hstop] at hr
  simp only [holderContPayoff, Nat.sub_self] at hr
  rw [holderExpectedPayoff_zero hplan] at hr
  -- Fighting to the budget wins against every mover type.
  have hterm : ∀ i, μH k i * (value j - κ * ((B : ℝ) - k)) ≤
      μH k i * holderPlanPayoff κ (value j) (σ i (k + 1) - k) (B - k) := by
    intro i
    have hle : σ i (k + 1) ≤ B := (h.mover_rule i).stop_le_budget hkB
    have hk1 := hplan i
    have hcast : ((σ i (k + 1) - k : ℕ) : ℝ) ≤ (B : ℝ) - k := by
      rw [Nat.cast_sub (by omega)]
      exact sub_le_sub_right (by exact_mod_cast hle) _
    refine mul_le_mul_of_nonneg_left ?_ ((h.holder_belief k).1 i)
    rw [holderPlanPayoff, ite_eq_right (by omega)]
    nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [← sum_mul, (h.holder_belief k).2, one_mul] at hsum
  rw [holderExpectedPayoff] at hr
  linarith

end Equilibrium

end LeanInterp.SwarmCollusion
