import LeanInterp.SwarmCollusion.AttritionPrivate

/-!
# Equilibrium withdrawal wars last at most two moves (swarm collusion draft, Section 5.3)

`AttritionPrivate.lean` gives a Bayes–Nash equilibrium of the plan game in which the war lasts two
moves with positive probability. Here we prove that no equilibrium does better. In every
Bayes–Nash equilibrium with a positive cost per move, every war between types of positive
probability takes at most two moves (`bayesNash_war_le_two`). So the conjecture that more value
levels give longer equilibrium wars is false (`not_longWarsExist`).

**The idea.** Moving from plan `x` to `x + 1` changes the mover's expected payoff by
`(v − κ) · Pr[holder plans x] − κ · Pr[holder plans more than x]`
(`moverExpectedPayoff_succ_sub`). The holder's gain from `y` to `y + 1` has the same form with
the mover's plans shifted by one (`holderExpectedPayoff_succ_sub`). Let `x̄` and `ȳ` be the
longest plans the two players use with positive probability.

* If `ȳ ≥ x̄ ≥ 2`: the longest mover plan must beat a holder type that plans `x̄ − 1`. That holder
  type must not gain by matching `x̄`, so its value is at most `κ`. Then it gains by planning one
  move less. Contradiction.
* If `1 ≤ ȳ < x̄`: the longest holder plan must beat a mover type that plans `ȳ`. That mover type
  must not gain by outlasting `ȳ`, so its value is at most `κ`. Then it gains by planning one move
  less. Contradiction.

So the longest mover plan is at most one move, or the holder never moves. Either way a war takes
at most two moves.

The bound concerns the plan game: alternating moves, plans fixed at the start, one plan per type.
A type that mixes over several best plans is covered by splitting it into several types with the
same value. Every perfect Bayesian equilibrium gives a Bayes–Nash equilibrium of the plan game,
so the bound holds for it too (`perfectBayes_war_le_two` in `AttritionPerfectBayes.lean`). Long
withdrawal wars therefore need something this model leaves out.

## Main declarations

* `planMassEq`, `planMassGt`, `moverExpectedPayoff_succ_sub`, `holderExpectedPayoff_succ_sub`;
  helpers `planMassEq_nonneg`, `planMassGt_nonneg`, `le_planMassGt`, `le_planMassEq`,
  `planMassGt_eq_zero`, `exists_of_planMassEq_pos`, `exists_longest_plan`.
* `bayesNash_case_holder_longer`, `bayesNash_case_mover_longer`, `bayesNash_war_le_two`.
* `LongWarsExist`, `not_longWarsExist`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### The gain from one more planned move -/

/-- The probability `Pr[plan = x]` that the other player plans exactly `x` moves. -/
noncomputable def planMassEq (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ j, p j * if plan j = x then 1 else 0

/-- The probability `Pr[plan > x]` that the other player plans more than `x` moves. -/
noncomputable def planMassGt (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) : ℝ :=
  ∑ j, p j * if x < plan j then 1 else 0

/-- **The mover's gain from one more planned move.** Going from `x` to `x + 1` wins `v − κ` more
against a holder that plans exactly `x`, costs `κ` more against a holder that plans more, and
changes nothing against a holder that plans less. -/
theorem moverExpectedPayoff_succ_sub (κ v : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (x : ℕ) :
    moverExpectedPayoff κ v p plan (x + 1) - moverExpectedPayoff κ v p plan x =
      (v - κ) * planMassEq p plan x - κ * planMassGt p plan x := by
  simp only [moverExpectedPayoff, planMassEq, planMassGt, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold moverPlanPayoff
  rcases lt_trichotomy (plan j) x with h | h | h
  · simp only [h, Nat.lt_succ_of_lt h, h.ne, ↓reduceIte, not_lt.mpr h.le]
    ring
  · simp only [h, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
    ring
  · simp only [h, h.ne', not_lt.mpr h.le, not_lt.mpr (Nat.succ_le_of_lt h), ↓reduceIte]
    push_cast
    ring

/-- **The holder's gain from one more planned move.** Going from `y` to `y + 1` wins `w − κ` more
against a mover that plans exactly `y + 1`, costs `κ` more against a mover that plans more, and
changes nothing against a mover that plans less. -/
theorem holderExpectedPayoff_succ_sub (κ w : ℝ) (p : ι → ℝ) (plan : ι → ℕ) (y : ℕ) :
    holderExpectedPayoff κ w p plan (y + 1) - holderExpectedPayoff κ w p plan y =
      (w - κ) * planMassEq p plan (y + 1) - κ * planMassGt p plan (y + 1) := by
  simp only [holderExpectedPayoff, planMassEq, planMassGt, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold holderPlanPayoff
  rcases lt_trichotomy (plan i) (y + 1) with h | h | h
  · simp only [h.ne, not_lt.mpr (Nat.le_of_lt_succ h), not_lt.mpr h.le, ↓reduceIte]
    ring
  · simp only [h, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
    push_cast
    ring
  · simp only [h, h.ne', show y < plan i by omega, ↓reduceIte]
    push_cast
    ring

/-- A probability mass is nonnegative. -/
theorem planMassEq_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (plan : ι → ℕ) (x : ℕ) :
    0 ≤ planMassEq p plan x :=
  sum_nonneg fun j _ => mul_nonneg (hp j) (by split_ifs <;> norm_num)

/-- A probability mass is nonnegative. -/
theorem planMassGt_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (plan : ι → ℕ) (x : ℕ) :
    0 ≤ planMassGt p plan x :=
  sum_nonneg fun j _ => mul_nonneg (hp j) (by split_ifs <;> norm_num)

/-- A type of positive probability that plans more than `x` gives `Pr[plan > x]` at least its
own probability. -/
theorem le_planMassGt {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {plan : ι → ℕ} {x : ℕ} {j₀ : ι}
    (hj₀ : x < plan j₀) : p j₀ ≤ planMassGt p plan x := by
  have h := single_le_sum (f := fun j => p j * if x < plan j then (1 : ℝ) else 0)
    (fun j _ => mul_nonneg (hp j) (by split_ifs <;> norm_num)) (mem_univ j₀)
  simp only [hj₀, ↓reduceIte, mul_one] at h
  exact h

/-- A type of positive probability that plans exactly `x` gives `Pr[plan = x]` at least its own
probability. -/
theorem le_planMassEq {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {plan : ι → ℕ} {x : ℕ} {j₀ : ι}
    (hj₀ : plan j₀ = x) : p j₀ ≤ planMassEq p plan x := by
  have h := single_le_sum (f := fun j => p j * if plan j = x then (1 : ℝ) else 0)
    (fun j _ => mul_nonneg (hp j) (by split_ifs <;> norm_num)) (mem_univ j₀)
  simp only [hj₀, ↓reduceIte, mul_one] at h
  exact h

/-- If no type of positive probability plans more than `x`, then `Pr[plan > x] = 0`. -/
theorem planMassGt_eq_zero {p : ι → ℝ} {plan : ι → ℕ} {x : ℕ}
    (h : ∀ j, 0 < p j → plan j ≤ x) (hp : ∀ j, 0 ≤ p j) : planMassGt p plan x = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rcases eq_or_lt_of_le (hp j) with h0 | hpos
  · rw [← h0, zero_mul]
  · simp only [not_lt.mpr (h j hpos), ↓reduceIte, mul_zero]

/-- If `Pr[plan = x] > 0`, some type of positive probability plans exactly `x`. -/
theorem exists_of_planMassEq_pos {p : ι → ℝ} {plan : ι → ℕ} {x : ℕ}
    (h : 0 < planMassEq p plan x) : ∃ j, 0 < p j ∧ plan j = x := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  -- Every term is at most `0`: a type that plans `x` has probability at most `0`.
  have hle : planMassEq p plan x ≤ 0 := sum_nonpos fun j _ => by
    by_cases hx : plan j = x
    · simp only [hx, ↓reduceIte, mul_one]
      exact not_lt.mp fun hpos => hno j hpos hx
    · simp only [hx, ↓reduceIte, mul_zero, le_refl]
  linarith

/-! ### The bound -/

/-- **No mover plans two moves against a holder that plans at least as long.** Under the
hypotheses of `bayesNash_war_le_two`, if a holder type of positive probability plans at least
`x̄ ≥ 2`, the longest mover plan of positive probability, we reach a contradiction. -/
theorem bayesNash_case_holder_longer {κ : ℝ} (hκ : 0 < κ) {B : ℕ} {value prob : ι → ℝ}
    (hp : ∀ i, 0 ≤ prob i) {planM planH : ι → ℕ}
    (h : IsBayesNash κ B value prob planM planH) {i₀ j₀ : ι} (hi₀ : 0 < prob i₀)
    (hj₀ : 0 < prob j₀) (hmax : ∀ i, 0 < prob i → planM i ≤ planM i₀)
    (htwo : 2 ≤ planM i₀) (hlonger : planM i₀ ≤ planH j₀) : False := by
  obtain ⟨x, hx⟩ : ∃ x, planM i₀ = x + 2 := ⟨planM i₀ - 2, by omega⟩
  -- The longest mover type prefers `x + 2` to `x + 1`.
  have hm := (h.1 i₀).2 (x + 1) (by have := (h.1 i₀).1; omega)
  have hgain := moverExpectedPayoff_succ_sub κ (value i₀) prob planH (x + 1)
  rw [hx] at hm
  have hgt : prob j₀ ≤ planMassGt prob planH (x + 1) := le_planMassGt hp (by omega)
  -- So some holder type of positive probability plans exactly `x + 1`.
  have heq : 0 < planMassEq prob planH (x + 1) := by
    by_contra hle
    have h0 : planMassEq prob planH (x + 1) = 0 :=
      le_antisymm (not_lt.mp hle) (planMassEq_nonneg hp _ _)
    rw [h0, mul_zero, zero_sub] at hgain
    nlinarith [mul_pos hκ (hj₀.trans_le hgt)]
  obtain ⟨j₁, hj₁, hplan₁⟩ := exists_of_planMassEq_pos heq
  -- That holder type does not gain by planning `x + 2`, so its value is at most `κ`.
  have hB : x + 2 ≤ B := hx ▸ (h.1 i₀).1
  have hh₁ := (h.2 j₁).2 (x + 2) hB
  rw [hplan₁] at hh₁
  have hgain₁ := holderExpectedPayoff_succ_sub κ (value j₁) prob planM (x + 1)
  have hgt₀ : planMassGt prob planM (x + 2) = 0 :=
    planMassGt_eq_zero (fun i hi => hx ▸ hmax i hi) hp
  have heq₀ : prob i₀ ≤ planMassEq prob planM (x + 2) := le_planMassEq hp hx
  rw [hgt₀, mul_zero, sub_zero] at hgain₁
  have hw : value j₁ ≤ κ := by
    by_contra hlt
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hlt)) (hi₀.trans_le heq₀)]
  -- Then it gains by planning `x` instead of `x + 1`.
  have hh₂ := (h.2 j₁).2 x (by omega)
  rw [hplan₁] at hh₂
  have hgain₂ := holderExpectedPayoff_succ_sub κ (value j₁) prob planM x
  have hgt₂ : prob i₀ ≤ planMassGt prob planM (x + 1) := le_planMassGt hp (by omega)
  have heq₂ := planMassEq_nonneg hp planM (x + 1)
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) heq₂, mul_pos hκ (hi₀.trans_le hgt₂)]

/-- **The longest holder plan cannot be shorter than a mover plan.** Under the hypotheses of
`bayesNash_war_le_two`, if the longest holder plan `ȳ ≥ 1` of positive probability is shorter
than some mover plan of positive probability, we reach a contradiction. -/
theorem bayesNash_case_mover_longer {κ : ℝ} (hκ : 0 < κ) {B : ℕ} {value prob : ι → ℝ}
    (hp : ∀ i, 0 ≤ prob i) {planM planH : ι → ℕ}
    (h : IsBayesNash κ B value prob planM planH) {i₀ j₀ : ι} (hi₀ : 0 < prob i₀)
    (hj₀ : 0 < prob j₀) (hmax : ∀ j, 0 < prob j → planH j ≤ planH j₀)
    (hone : 1 ≤ planH j₀) (hlonger : planH j₀ < planM i₀) : False := by
  obtain ⟨y, hy⟩ : ∃ y, planH j₀ = y + 1 := ⟨planH j₀ - 1, by omega⟩
  -- The longest holder type prefers `y + 1` to `y`.
  have hh := (h.2 j₀).2 y (by have := (h.2 j₀).1; omega)
  have hgain := holderExpectedPayoff_succ_sub κ (value j₀) prob planM y
  rw [hy] at hh
  have hgt : prob i₀ ≤ planMassGt prob planM (y + 1) := le_planMassGt hp (by omega)
  -- So some mover type of positive probability plans exactly `y + 1`.
  have heq : 0 < planMassEq prob planM (y + 1) := by
    by_contra hle
    have h0 : planMassEq prob planM (y + 1) = 0 :=
      le_antisymm (not_lt.mp hle) (planMassEq_nonneg hp _ _)
    rw [h0, mul_zero, zero_sub] at hgain
    nlinarith [mul_pos hκ (hi₀.trans_le hgt)]
  obtain ⟨i₁, hi₁, hplan₁⟩ := exists_of_planMassEq_pos heq
  -- That mover type does not gain by planning `y + 2`, so its value is at most `κ`.
  have hB : y + 2 ≤ B := by have := (h.1 i₀).1; omega
  have hm₁ := (h.1 i₁).2 (y + 2) hB
  rw [hplan₁] at hm₁
  have hgain₁ := moverExpectedPayoff_succ_sub κ (value i₁) prob planH (y + 1)
  have hgt₀ : planMassGt prob planH (y + 1) = 0 :=
    planMassGt_eq_zero (fun j hj => hy ▸ hmax j hj) hp
  have heq₀ : prob j₀ ≤ planMassEq prob planH (y + 1) := le_planMassEq hp hy
  rw [hgt₀, mul_zero, sub_zero] at hgain₁
  have hv : value i₁ ≤ κ := by
    by_contra hlt
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hlt)) (hj₀.trans_le heq₀)]
  -- Then it gains by planning `y` instead of `y + 1`.
  have hm₂ := (h.1 i₁).2 y (by omega)
  rw [hplan₁] at hm₂
  have hgain₂ := moverExpectedPayoff_succ_sub κ (value i₁) prob planH y
  have hgt₂ : prob j₀ ≤ planMassGt prob planH y := le_planMassGt hp (by omega)
  have heq₂ := planMassEq_nonneg hp planH y
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) heq₂, mul_pos hκ (hj₀.trans_le hgt₂)]

omit [Fintype ι] in
/-- The longest plan of positive probability exists when some type has positive probability. -/
theorem exists_longest_plan [Finite ι] {prob : ι → ℝ} (plan : ι → ℕ) {i : ι} (hi : 0 < prob i) :
    ∃ i₀, 0 < prob i₀ ∧ ∀ i, 0 < prob i → plan i ≤ plan i₀ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀, hmem, hmax⟩ := exists_max_image (univ.filter fun i => 0 < prob i) plan
    ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  exact ⟨i₀, (mem_filter.mp hmem).2, fun i hi => hmax i (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩

/-- **Every equilibrium war takes at most two moves.** In a Bayes–Nash equilibrium of the plan
game with a positive cost per move and nonnegative type probabilities, a war between a mover type
and a holder type of positive probability takes at most two moves in total. -/
theorem bayesNash_war_le_two {κ : ℝ} (hκ : 0 < κ) {B : ℕ} {value prob : ι → ℝ}
    (hp : ∀ i, 0 ≤ prob i) {planM planH : ι → ℕ}
    (h : IsBayesNash κ B value prob planM planH) {i j : ι} (hi : 0 < prob i)
    (hj : 0 < prob j) :
    (warMoves (planM i) (planH j)).1 + (warMoves (planM i) (planH j)).2 ≤ 2 := by
  obtain ⟨i₀, hi₀, hmaxM⟩ := exists_longest_plan planM hi
  obtain ⟨j₀, hj₀, hmaxH⟩ := exists_longest_plan planH hj
  have hxi := hmaxM i hi
  have hyj := hmaxH j hj
  -- Either the longest mover plan is at most one move, or the holder never moves.
  have hcases : planM i₀ ≤ 1 ∨ planH j₀ = 0 := by
    rcases le_or_gt (planM i₀) 1 with h1 | h1
    · exact Or.inl h1
    rcases Nat.eq_zero_or_pos (planH j₀) with h0 | h0
    · exact Or.inr h0
    exfalso
    rcases le_or_gt (planM i₀) (planH j₀) with hle | hlt
    · exact bayesNash_case_holder_longer hκ hp h hi₀ hj₀ hmaxM h1 hle
    · exact bayesNash_case_mover_longer hκ hp h hi₀ hj₀ hmaxH h0 hlt
  rw [warMoves_eq]
  split_ifs <;> dsimp only <;> omega

/-- **Refuted: wars of any length.** The statement that for every length `N` some finite value
law, cost, budget and Bayes–Nash equilibrium of the plan game give a war of at least `N` moves
with positive probability, with no player exhausting its budget. `not_longWarsExist` shows that
it is false. -/
def LongWarsExist : Prop :=
  ∀ N : ℕ, ∃ (k : ℕ) (value prob : Fin k → ℝ) (κ : ℝ) (B : ℕ) (planM planH : Fin k → ℕ),
    (∀ i, 0 ≤ prob i) ∧ ∑ i, prob i = 1 ∧ 0 < κ ∧
      IsBayesNash κ B value prob planM planH ∧
      (∃ i j, 0 < prob i * prob j ∧
        N ≤ (warMoves (planM i) (planH j)).1 + (warMoves (planM i) (planH j)).2) ∧
      ∀ i j, (warMoves (planM i) (planH j)).1 < B ∧ (warMoves (planM i) (planH j)).2 < B

/-- **Equilibrium wars of three moves do not exist.** `LongWarsExist` fails already at `N = 3`,
by `bayesNash_war_le_two`. -/
theorem not_longWarsExist : ¬ LongWarsExist := by
  intro hlong
  obtain ⟨k, value, prob, κ, B, planM, planH, hp, -, hκ, h, ⟨i, j, hij, hN⟩, -⟩ := hlong 3
  have hi : 0 < prob i := by
    rcases eq_or_lt_of_le (hp i) with h0 | hpos
    · rw [← h0, zero_mul] at hij; exact absurd hij (lt_irrefl 0)
    · exact hpos
  have hj : 0 < prob j := pos_of_mul_pos_right hij (hp i)
  have := bayesNash_war_le_two hκ hp h hi hj
  omega

end LeanInterp.SwarmCollusion
