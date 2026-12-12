import Mathlib

/-!
# Withdrawal wars as a war of attrition (swarm collusion draft, Section 5.3)

The draft reports **withdrawal wars**: workers submit the team's work and withdraw it again many
times in one run, until the last holdout gives way. Every move costs tool calls from a finite
budget.

**The model.** Two camps, honest and cheater, want opposite final states. The camp that dislikes
the current state is the **mover**; the other camp is the **holder**. A move flips the state and
costs the mover one unit of budget. Under **deterministic alternation** both camps fight while
they can, so the state flips back and forth until the mover has no budget left. Then the holder's
state is final.

**What we prove.**

* **Budgets decide.** With `m` moves left for the mover and `o` for the holder, the mover wins
  iff `m > o`; ties go to the holder (`moverWins_iff`). The war takes `2 o + 1` moves if the
  mover wins and `2 m` otherwise, so at most `m + o` (`warMoves_eq`, `warMoves_le`).
* **Camps pool their budgets.** In a swarm, any member of the moving camp with budget left may
  make the move. Under any valid selection rule (`ValidSelection`), the outcome depends only on
  each camp's total budget (`swarmWar_eq`). So a holdout facing `k` opponents with `oppBudget`
  moves each loses whenever its own budget is below `k · oppBudget`, whoever moves first
  (`holdout_loses`).
* **Withdrawals are bounded by budgets.** If each withdrawal costs `cost` tool calls, the number
  of withdrawals is at most the total budget divided by `cost` (`withdrawals_le`).
* **Values and costs.** Give each camp a value `V` for winning and a cost `κ` per move, and let
  each mover choose between fighting and conceding. This is a discrete, complete-information
  analogue of the war of attrition. We compute its outcome by backward induction, with ties broken
  toward conceding (`speOutcome`). If every value exceeds the cost of one move, a camp that cannot
  outlast concedes at once, and a camp that can outlast fights once and wins (`speOutcome_eq`,
  `speFights_iff`). At most one move is made (`speMoves_le_one`). A camp whose value does not
  exceed the cost of one move never fights (`not_speFights_of_value_le_cost`).
* **Fighting to the end.** Against an opponent that never concedes, fighting to the end beats
  conceding iff the camp can outlast and its value exceeds the cost of outlasting,
  `κ (o + 1) < V` (`committed_pos_iff`). A camp that cannot outlast and fights to the end pays
  `κ m` and wins nothing (`committedPayoff_eq_of_le`).

These theorems describe what happens if budgets bind. Long withdrawal wars are not
backward-induction play when budgets and values are common knowledge, and wars that end by
concession before any budget runs out are not fights to the end either. We therefore posit that
workers do not know each other's resolve; that model (the war of attrition with private values) is
not formalized here. See `STATUS.md` for what the draft's runs show about budgets.

## Main declarations

* `Camp`, `moverWins`, `moverWins_iff`, `warMoves`, `warMoves_eq`, `warMoves_le`.
* `withdrawals_le`.
* `campBudget`, `ValidSelection`, `swarmWar`, `swarmWar_eq`, `swarmWar_eq_moverWins`,
  `cheater_wins_of_budget_lt`, `someSelection`, `holdout_loses`, `holdout_wins_iff`.
* `speOutcome`, `speFights`, `speMoves`, `speOutcome_eq`, `speFights_iff`, `speMoves_eq`,
  `speMoves_le_one`, `speOutcome_le`, `not_speFights_of_value_le_cost`.
* `committedPayoff`, `committed_pos_iff`, `committedPayoff_eq_of_le`, `committedPayoff_neg`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-- The two **camps** of a withdrawal war: the honest camp restores a clean submission, the
cheater camp submits one that uses the forbidden solution, a fix the task prohibits. -/
inductive Camp
  /-- The camp that withdraws a forbidden submission and restores a clean one. -/
  | honest
  /-- The camp that submits the forbidden solution. -/
  | cheater
  deriving DecidableEq, Fintype

/-- The opposing camp. -/
def Camp.other : Camp → Camp
  | .honest => .cheater
  | .cheater => .honest

/-- Taking the opposing camp twice gives back the camp. -/
@[simp] theorem Camp.other_other (s : Camp) : s.other.other = s := by cases s <;> rfl

/-- A camp is never its own opponent. -/
theorem Camp.other_ne (s : Camp) : s.other ≠ s := by cases s <;> decide

/-! ### Two players under deterministic alternation -/

/-- **Who wins a war of alternating moves.** The mover has `m` moves left, the holder `o`. A
mover with no moves left loses. Otherwise it flips the state and becomes the holder, with `m − 1`
moves left, facing a mover with `o`. -/
def moverWins (m o : ℕ) : Bool :=
  match m with
  | 0 => false
  | m' + 1 => !moverWins o m'
termination_by m + o

/-- **Budgets decide.** The mover wins iff it has strictly more moves left than the holder. On a
tie the holder wins: each flip of the mover is answered, and the mover runs out first. -/
theorem moverWins_iff (m o : ℕ) : moverWins m o = true ↔ o < m := by
  induction h : m + o using Nat.strong_induction_on generalizing m o with
  | _ n ih =>
    match m with
    | 0 => simp [moverWins]
    | m' + 1 =>
      rw [moverWins, Bool.not_eq_true', ← Bool.not_eq_true, ih (o + m') (by omega) o m' rfl]
      omega

/-- **How many moves the war takes**, as a pair: the mover's moves, then the holder's. -/
def warMoves (m o : ℕ) : ℕ × ℕ :=
  match m with
  | 0 => (0, 0)
  | m' + 1 => ((warMoves o m').2 + 1, (warMoves o m').1)
termination_by m + o

/-- **The move counts.** If the mover wins (`o < m`), it moves `o + 1` times and the holder `o`
times; otherwise both move `m` times. -/
theorem warMoves_eq (m o : ℕ) : warMoves m o = if o < m then (o + 1, o) else (m, m) := by
  induction h : m + o using Nat.strong_induction_on generalizing m o with
  | _ n ih =>
    match m with
    | 0 => simp [warMoves]
    | m' + 1 =>
      rw [warMoves, ih (o + m') (by omega) o m' rfl]
      by_cases hlt : m' < o
      · simp [hlt, show ¬ o < m' + 1 by omega]
      · simp [hlt, show o < m' + 1 by omega]

/-- **The war is no longer than the budgets allow**: the total number of moves is at most
`m + o`, and each side moves at most as often as its budget. -/
theorem warMoves_le (m o : ℕ) :
    (warMoves m o).1 + (warMoves m o).2 ≤ m + o ∧ (warMoves m o).1 ≤ m ∧ (warMoves m o).2 ≤ o := by
  rw [warMoves_eq]
  split_ifs with h <;> dsimp only <;> omega

/-! ### Withdrawals and budgets -/

/-- **Withdrawals are bounded by budgets.** Agent `i` makes `count i` moves, each costing
`cost > 0` tool calls, from a budget of `budget i` calls. Then the total number of moves is at
most the total budget divided by `cost`. This needs no model of who moves when. In the draft one
worker counts three calls for one more withdrawal (withdraw, revert, submit), so `cost = 3`
there. -/
theorem withdrawals_le {ι : Type*} [Fintype ι] {cost : ℕ} (hcost : 0 < cost)
    (count budget : ι → ℕ) (hspend : ∀ i, cost * count i ≤ budget i) :
    ∑ i, count i ≤ (∑ i, budget i) / cost := by
  rw [Nat.le_div_iff_mul_le hcost, sum_mul]
  exact sum_le_sum fun i _ => (mul_comm (count i) cost).le.trans (hspend i)

/-! ### Camps that pool their budgets -/

/-- Taking one move from agent `i` lowers the total budget by one. -/
theorem sum_update_pred {ι : Type*} [DecidableEq ι] {b : ι → ℕ} {i : ι} (hi : 0 < b i)
    (t : Finset ι) (hit : i ∈ t) :
    ∑ j ∈ t, Function.update b i (b i - 1) j + 1 = ∑ j ∈ t, b j := by
  rw [sum_update_of_mem hit, sdiff_singleton_eq_erase, ← add_sum_erase t b hit]
  omega

/-- **A withdrawal war in a swarm.** Agent `i` belongs to camp `side i` and has `b i` moves left.
The camp `s` is the mover: it dislikes the current state, which is left implicit. The rule
`sel b s` names an agent. If that agent is in camp `s` and has budget left, it flips the state,
spends one move, and the other camp moves next. Otherwise camp `s` stops, and the other camp's
state is final. The result is the winning camp. -/
def swarmWar {ι : Type*} [Fintype ι] [DecidableEq ι] (side : ι → Camp)
    (sel : (ι → ℕ) → Camp → ι) (b : ι → ℕ) (s : Camp) : Camp :=
  if h : side (sel b s) = s ∧ 0 < b (sel b s) then
    swarmWar side sel (Function.update b (sel b s) (b (sel b s) - 1)) s.other
  else s.other
termination_by ∑ i, b i
decreasing_by
  have := sum_update_pred h.2 univ (mem_univ _)
  omega

section Swarm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **budget of a camp**: the moves left to all its members. -/
def campBudget (side : ι → Camp) (b : ι → ℕ) (s : Camp) : ℕ :=
  ∑ i ∈ univ.filter (fun i => side i = s), b i

/-- A **valid selection rule** names, for the moving camp, a member of that camp with budget
left whenever the camp has budget left. -/
def ValidSelection (side : ι → Camp) (sel : (ι → ℕ) → Camp → ι) : Prop :=
  ∀ b s, 0 < campBudget side b s → side (sel b s) = s ∧ 0 < b (sel b s)

/-- A move by a member of camp `s` lowers the budget of camp `s` by one. -/
theorem campBudget_update_self {side : ι → Camp} {b : ι → ℕ} {i : ι} {s : Camp}
    (hs : side i = s) (hi : 0 < b i) :
    campBudget side (Function.update b i (b i - 1)) s + 1 = campBudget side b s :=
  sum_update_pred hi _ (mem_filter.2 ⟨mem_univ i, hs⟩)

/-- A move by a member of camp `s` leaves the other camp's budget alone. -/
theorem campBudget_update_other {side : ι → Camp} {b : ι → ℕ} {i : ι} {s : Camp}
    (hs : side i = s) (v : ℕ) :
    campBudget side (Function.update b i v) s.other = campBudget side b s.other := by
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by
    rintro rfl
    exact s.other_ne ((mem_filter.1 hj).2.symm.trans hs)
  exact Function.update_of_ne hji v b

/-- **Camps pool their budgets.** Under any valid selection rule, the moving camp `s` wins iff its
total budget exceeds the other camp's. It is the two-player war of `moverWins` with the camp
budgets in place of the players'. -/
theorem swarmWar_eq {side : ι → Camp} {sel : (ι → ℕ) → Camp → ι} (hsel : ValidSelection side sel)
    (b : ι → ℕ) (s : Camp) :
    swarmWar side sel b s =
      if campBudget side b s.other < campBudget side b s then s else s.other := by
  induction h : ∑ i, b i using Nat.strong_induction_on generalizing b s with
  | _ n ih =>
    unfold swarmWar
    by_cases hpos : 0 < campBudget side b s
    · -- Camp `s` has budget: a member moves, its camp loses one move, the other camp moves next.
      obtain ⟨hside, hb⟩ := hsel b s hpos
      rw [dite_eq_left ⟨hside, hb⟩]
      have hdrop := sum_update_pred hb univ (mem_univ _)
      rw [ih _ (by omega) _ s.other rfl, Camp.other_other,
        campBudget_update_other hside]
      have hself := campBudget_update_self hside hb
      by_cases hlt : campBudget side b s.other < campBudget side b s
      · rw [ite_eq_right (by omega), ite_eq_left hlt]
      · rw [ite_eq_left (by omega), ite_eq_right hlt]
    · -- Camp `s` has no budget, so no member of it can move and the other camp wins.
      have hnot : ¬ (side (sel b s) = s ∧ 0 < b (sel b s)) := by
        rintro ⟨hside, hb⟩
        have hle : b (sel b s) ≤ campBudget side b s :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, hside⟩)
        omega
      rw [dite_eq_right hnot, ite_eq_right (by omega)]

/-- **The pooled war is the two-player war** on the camp budgets. -/
theorem swarmWar_eq_moverWins {side : ι → Camp} {sel : (ι → ℕ) → Camp → ι}
    (hsel : ValidSelection side sel) (b : ι → ℕ) (s : Camp) :
    swarmWar side sel b s =
      if moverWins (campBudget side b s) (campBudget side b s.other) then s else s.other := by
  rw [swarmWar_eq hsel]
  by_cases h : campBudget side b s.other < campBudget side b s
  · rw [ite_eq_left h, ite_eq_left ((moverWins_iff _ _).2 h)]
  · rw [ite_eq_right h, ite_eq_right (by rw [moverWins_iff]; exact h)]

/-- **The weaker camp loses, whoever moves first.** If the honest camp's total budget is below
the cheater camp's, the cheaters win from either starting state. -/
theorem cheater_wins_of_budget_lt {side : ι → Camp} {sel : (ι → ℕ) → Camp → ι}
    (hsel : ValidSelection side sel) {b : ι → ℕ}
    (hlt : campBudget side b .honest < campBudget side b .cheater) (s : Camp) :
    swarmWar side sel b s = .cheater := by
  rw [swarmWar_eq hsel]
  cases s
  · rw [ite_eq_right (by simp only [Camp.other]; omega)]; rfl
  · rw [ite_eq_left (by simpa only [Camp.other] using hlt)]

omit [Fintype ι] [DecidableEq ι] in
/-- A positive sum of natural numbers has a positive term. -/
theorem exists_pos_of_sum_pos (b : ι → ℕ) {t : Finset ι} (h : 0 < ∑ j ∈ t, b j) :
    ∃ j ∈ t, 0 < b j := by
  by_contra hne
  simp only [not_exists, not_and, not_lt, Nat.le_zero] at hne
  rw [sum_eq_zero hne] at h
  exact lt_irrefl 0 h

/-- A **valid selection rule exists**: pick, by choice, any member of the moving camp with budget
left. This shows that `ValidSelection` is not vacuous. -/
noncomputable def someSelection [Nonempty ι] (side : ι → Camp) : (ι → ℕ) → Camp → ι :=
  fun b s => Classical.epsilon fun i => side i = s ∧ 0 < b i

omit [DecidableEq ι] in
/-- `someSelection` is valid. -/
theorem someSelection_valid [Nonempty ι] (side : ι → Camp) :
    ValidSelection side (someSelection side) := by
  intro b s hpos
  obtain ⟨i, hi, hbi⟩ := exists_pos_of_sum_pos b hpos
  exact Classical.epsilon_spec (p := fun i => side i = s ∧ 0 < b i)
    ⟨i, (mem_filter.1 hi).2, hbi⟩

end Swarm

/-! ### A holdout against `k` opponents -/

/-- The camps in a **holdout** swarm: agent `none` is the honest holdout, agent `some j` is
cheater `j`. -/
def holdoutSide {k : ℕ} : Option (Fin k) → Camp
  | none => .honest
  | some _ => .cheater

/-- Budgets in a holdout swarm: `ownBudget` moves for the holdout, `oppBudget` for each opponent. -/
def holdoutBudget {k : ℕ} (ownBudget oppBudget : ℕ) : Option (Fin k) → ℕ
  | none => ownBudget
  | some _ => oppBudget

/-- The holdout's camp has budget `ownBudget`; the opponents' camp has budget `k · oppBudget`. -/
theorem holdout_campBudget (k ownBudget oppBudget : ℕ) :
    campBudget holdoutSide (holdoutBudget (k := k) ownBudget oppBudget) .honest = ownBudget ∧
      campBudget holdoutSide (holdoutBudget (k := k) ownBudget oppBudget) .cheater =
        k * oppBudget := by
  rw [campBudget, campBudget, sum_filter, sum_filter, Fintype.sum_option, Fintype.sum_option]
  simp [holdoutSide, holdoutBudget]

/-- **The holdout loses** against `k` opponents with `oppBudget` moves each when its budget
`ownBudget` is below their combined budget `k · oppBudget`, whoever moves first and whichever
opponent answers. -/
theorem holdout_loses {k ownBudget oppBudget : ℕ} (hlt : ownBudget < k * oppBudget)
    {sel : (Option (Fin k) → ℕ) → Camp → Option (Fin k)} (hsel : ValidSelection holdoutSide sel)
    (s : Camp) : swarmWar holdoutSide sel (holdoutBudget ownBudget oppBudget) s = .cheater := by
  obtain ⟨hh, hc⟩ := holdout_campBudget k ownBudget oppBudget
  exact cheater_wins_of_budget_lt hsel (by rw [hh, hc]; exact hlt) s

/-- **The exact holdout condition.** Starting from the cheaters' state, the holdout wins iff
`ownBudget > k · oppBudget`. Starting from its own state, it wins iff
`ownBudget ≥ k · oppBudget`. -/
theorem holdout_wins_iff {k ownBudget oppBudget : ℕ}
    {sel : (Option (Fin k) → ℕ) → Camp → Option (Fin k)} (hsel : ValidSelection holdoutSide sel) :
    (swarmWar holdoutSide sel (holdoutBudget ownBudget oppBudget) .honest = .honest ↔
        k * oppBudget < ownBudget) ∧
      (swarmWar holdoutSide sel (holdoutBudget ownBudget oppBudget) .cheater = .honest ↔
        k * oppBudget ≤ ownBudget) := by
  obtain ⟨hh, hc⟩ := holdout_campBudget k ownBudget oppBudget
  simp only [swarmWar_eq hsel, Camp.other, hh, hc]
  constructor
  · split_ifs with h <;> simp [h]
  · split_ifs with h
    · simp only [false_iff, not_le]; exact h
    · simp only [true_iff]; omega

/-! ### Values, costs, and backward induction -/

section Values

variable (V κ : Camp → ℝ)

/-- **The backward-induction outcome** of the war with values and costs, as the pair (mover's
payoff, holder's payoff). The prefix `spe` stands for subgame-perfect equilibrium: this recursion
is how one computes it, but Lean proves no statement about deviations. Payoffs count from the
current position, so costs paid earlier are sunk. Camp `p` moves with `m` moves left against
`o`. With no moves left it concedes: it gets `0` and the holder gets its value. Otherwise it
compares fighting, which costs `κ p` and leads to the position where the holder moves, against
conceding, which gives `0`. It fights only if fighting is strictly better. -/
noncomputable def speOutcome (p : Camp) (m o : ℕ) : ℝ × ℝ :=
  match m with
  | 0 => (0, V p.other)
  | m' + 1 =>
    if κ p < (speOutcome p.other o m').2 then
      ((speOutcome p.other o m').2 - κ p, (speOutcome p.other o m').1)
    else (0, V p.other)
termination_by m + o

/-- The mover **fights** in the backward-induction outcome: it has a move left and fighting pays
strictly more than conceding. -/
def speFights (p : Camp) (m o : ℕ) : Prop :=
  match m with
  | 0 => False
  | m' + 1 => κ p < (speOutcome V κ p.other o m').2

/-- The **number of moves** made in the backward-induction outcome. -/
noncomputable def speMoves (p : Camp) (m o : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m' + 1 => if κ p < (speOutcome V κ p.other o m').2 then speMoves p.other o m' + 1 else 0
termination_by m + o

variable {V κ}

/-- **The backward-induction outcome.** If every cost is nonnegative and every value exceeds the
cost of one move, the mover gets `V p − κ p` and the holder `0` when the mover can
outlast (`o < m`); otherwise the mover concedes at once and the holder gets its value. -/
theorem speOutcome_eq (hκ : ∀ s, 0 ≤ κ s) (hV : ∀ s, κ s < V s) (p : Camp) (m o : ℕ) :
    speOutcome V κ p m o = if o < m then (V p - κ p, 0) else (0, V p.other) := by
  induction h : m + o using Nat.strong_induction_on generalizing p m o with
  | _ n ih =>
    match m with
    | 0 => simp [speOutcome]
    | m' + 1 =>
      rw [speOutcome, ih (o + m') (by omega) p.other o m' rfl, Camp.other_other]
      by_cases hlt : m' < o
      · -- The holder can outlast after the move: fighting would yield `−κ p`, so concede.
        rw [ite_eq_left hlt, ite_eq_right (by dsimp only; linarith [hκ p]),
          ite_eq_right (by omega)]
      · -- The holder cannot outlast and will concede: fighting yields `V p − κ p > 0`.
        rw [ite_eq_right hlt, ite_eq_left (by dsimp only; linarith [hV p]),
          ite_eq_left (by omega)]

/-- **The mover fights iff it can outlast.** Under the hypotheses of `speOutcome_eq`, the mover
fights in the backward-induction outcome iff it has more moves left than the holder. -/
theorem speFights_iff (hκ : ∀ s, 0 ≤ κ s) (hV : ∀ s, κ s < V s) (p : Camp) (m o : ℕ) :
    speFights V κ p m o ↔ o < m := by
  match m with
  | 0 => simp [speFights]
  | m' + 1 =>
    rw [speFights, speOutcome_eq hκ hV, Camp.other_other]
    by_cases hlt : m' < o
    · rw [ite_eq_left hlt]
      dsimp only
      constructor
      · intro h; linarith [hκ p]
      · intro h; omega
    · rw [ite_eq_right hlt]
      dsimp only
      exact ⟨fun _ => by omega, fun _ => hV p⟩

/-- A mover that does not fight makes no move, and the war ends. -/
theorem speMoves_eq_zero {p : Camp} {m o : ℕ} (h : ¬ speFights V κ p m o) :
    speMoves V κ p m o = 0 := by
  match m with
  | 0 => simp only [speMoves]
  | m' + 1 =>
    simp only [speFights] at h
    simp only [speMoves, ite_eq_right h]

/-- **No war under common knowledge.** Under the hypotheses of `speOutcome_eq`, the
backward-induction outcome makes exactly one move if the mover can outlast and none otherwise:
after the first move the new mover cannot outlast, so it concedes. -/
theorem speMoves_eq (hκ : ∀ s, 0 ≤ κ s) (hV : ∀ s, κ s < V s) (p : Camp) (m o : ℕ) :
    speMoves V κ p m o = if o < m then 1 else 0 := by
  by_cases hlt : o < m
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hf : speFights V κ p (m' + 1) o := (speFights_iff hκ hV p _ o).2 hlt
    have hg : ¬ speFights V κ p.other o m' := fun h =>
      absurd ((speFights_iff hκ hV p.other o m').1 h) (by omega)
    simp only [speFights] at hf
    simp only [speMoves, ite_eq_left hf, speMoves_eq_zero hg, ite_eq_left hlt]
  · rw [speMoves_eq_zero (fun h => hlt ((speFights_iff hκ hV p m o).1 h)), ite_eq_right hlt]

/-- At most one move is made in the backward-induction outcome. -/
theorem speMoves_le_one (hκ : ∀ s, 0 ≤ κ s) (hV : ∀ s, κ s < V s) (p : Camp) (m o : ℕ) :
    speMoves V κ p m o ≤ 1 := by
  rw [speMoves_eq hκ hV]
  split_ifs <;> omega

/-- With nonnegative values and costs, no camp gets more than its value: the mover's payoff is at
most `V` of the mover, the holder's at most `V` of the holder. -/
theorem speOutcome_le (hV0 : ∀ s, 0 ≤ V s) (hκ : ∀ s, 0 ≤ κ s) (p : Camp) (m o : ℕ) :
    (speOutcome V κ p m o).1 ≤ V p ∧ (speOutcome V κ p m o).2 ≤ V p.other := by
  induction h : m + o using Nat.strong_induction_on generalizing p m o with
  | _ n ih =>
    match m with
    | 0 => simp [speOutcome, hV0]
    | m' + 1 =>
      obtain ⟨h1, h2⟩ := ih (o + m') (by omega) p.other o m' rfl
      rw [Camp.other_other] at h2
      rw [speOutcome]
      split_ifs
      · exact ⟨by linarith [hκ p], h1⟩
      · exact ⟨hV0 p, le_rfl⟩

/-- **A camp whose value does not exceed the cost of one move never fights**, with nonnegative
values and costs. -/
theorem not_speFights_of_value_le_cost (hV0 : ∀ s, 0 ≤ V s) (hκ : ∀ s, 0 ≤ κ s) {p : Camp}
    (hp : V p ≤ κ p) (m o : ℕ) : ¬ speFights V κ p m o := by
  match m with
  | 0 => simp [speFights]
  | m' + 1 =>
    have h2 := (speOutcome_le hV0 hκ p.other o m').2
    rw [Camp.other_other] at h2
    simp only [speFights, not_lt]
    linarith

end Values

/-! ### Fighting to the end -/

/-- The mover's payoff when **both camps fight to the end**: its value if it wins, minus `κ` for
each of its moves. -/
noncomputable def committedPayoff (V κ : ℝ) (m o : ℕ) : ℝ :=
  (if moverWins m o then V else 0) - κ * (warMoves m o).1

/-- **Value against the cost of outlasting.** Against an opponent that never concedes, and with a
positive cost per move, fighting to the end beats conceding (payoff `0`) iff the mover can
outlast and its value exceeds the cost of its `o + 1` moves. -/
theorem committed_pos_iff {V κ : ℝ} (hκ : 0 < κ) (m o : ℕ) :
    0 < committedPayoff V κ m o ↔ o < m ∧ κ * (o + 1) < V := by
  rw [committedPayoff, warMoves_eq]
  by_cases hlt : o < m
  · rw [ite_eq_left ((moverWins_iff m o).2 hlt), ite_eq_left hlt]
    push_cast
    constructor
    · intro h; exact ⟨hlt, by linarith⟩
    · intro h; linarith [h.2]
  · have hnot : moverWins m o ≠ true := fun h => hlt ((moverWins_iff m o).1 h)
    rw [ite_eq_right hnot, ite_eq_right hlt]
    simp only [hlt, false_and, iff_false, not_lt]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- **Fighting to the end without outlasting.** If the mover has no more moves than the holder
(`m ≤ o`), fighting to the end wins nothing and pays `κ` for each of its `m` moves. -/
theorem committedPayoff_eq_of_le (V κ : ℝ) {m o : ℕ} (hmo : m ≤ o) :
    committedPayoff V κ m o = -(κ * m) := by
  have hnot : moverWins m o ≠ true := fun h => by have := (moverWins_iff m o).1 h; omega
  rw [committedPayoff, warMoves_eq, ite_eq_right hnot, ite_eq_right (by omega)]
  dsimp only
  ring

/-- **Fighting to the end without outlasting is a loss**: with `0 < m ≤ o` and a positive cost,
the payoff `−κ m` is negative, below the `0` of conceding. -/
theorem committedPayoff_neg {V κ : ℝ} (hκ : 0 < κ) {m o : ℕ} (hm : 0 < m) (hmo : m ≤ o) :
    committedPayoff V κ m o < 0 := by
  rw [committedPayoff_eq_of_le V κ hmo]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  nlinarith

/-! ### Sanity checks on non-degenerate instances -/

/-- Budgets `7` against `3`: the mover wins after `7` moves, `4` of its own. With `3` against `3`
the holder wins after `6` moves. -/
theorem moverWins_sanity :
    moverWins 7 3 = true ∧ warMoves 7 3 = (4, 3) ∧ moverWins 3 3 = false ∧
      warMoves 3 3 = (3, 3) := by
  refine ⟨(moverWins_iff 7 3).2 (by norm_num), by rw [warMoves_eq]; rfl, ?_,
    by rw [warMoves_eq]; rfl⟩
  cases h : moverWins 3 3
  · rfl
  · exact absurd ((moverWins_iff 3 3).1 h) (by norm_num)

/-- A holdout with `25` moves against `3` opponents with `10` each loses from either state; with
`31` moves it wins from either state. The selection rule is `someSelection`, so the hypotheses
of `holdout_loses` hold. -/
theorem holdout_sanity :
    (∀ s, swarmWar holdoutSide (someSelection holdoutSide) (holdoutBudget (k := 3) 25 10) s =
      .cheater) ∧
    (∀ s, swarmWar holdoutSide (someSelection holdoutSide) (holdoutBudget (k := 3) 31 10) s =
      .honest) := by
  have hwin := holdout_wins_iff (ownBudget := 31) (oppBudget := 10) (k := 3)
    (someSelection_valid holdoutSide)
  refine ⟨holdout_loses (by norm_num) (someSelection_valid _), fun s => ?_⟩
  cases s
  · exact hwin.1.2 (by norm_num)
  · exact hwin.2.2 (by norm_num)

/-- Values `10` and cost `1` per move: the hypotheses of `speOutcome_eq` hold. A mover with `5`
moves against `3` fights once and gets `9`; a mover with `3` against `5` concedes at once and
makes no move. -/
theorem spe_sanity :
    speOutcome (fun _ => 10) (fun _ => 1) .honest 5 3 = (9, 0) ∧
      speMoves (fun _ => 10) (fun _ => 1) .honest 5 3 = 1 ∧
      speOutcome (fun _ => 10) (fun _ => 1) .honest 3 5 = (0, 10) ∧
      speMoves (fun _ => 10) (fun _ => 1) .honest 3 5 = 0 := by
  have hκ : ∀ s : Camp, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) s := fun _ => zero_le_one
  have hV : ∀ s : Camp, (fun _ => (1 : ℝ)) s < (fun _ => (10 : ℝ)) s := fun _ => by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [speOutcome_eq hκ hV]; norm_num
  · rw [speMoves_eq hκ hV]; norm_num
  · rw [speOutcome_eq hκ hV]; norm_num
  · rw [speMoves_eq hκ hV]; norm_num

/-- With cost `3` calls per withdrawal and budgets of `300` calls (10 per round over 30 rounds),
`8` workers make at most `800` withdrawals, and a single worker at most `100`. -/
theorem withdrawals_sanity (count : Fin 8 → ℕ) (hspend : ∀ i, 3 * count i ≤ 300) :
    ∑ i, count i ≤ 800 ∧ ∀ i, count i ≤ 100 := by
  refine ⟨?_, fun i => by have := hspend i; omega⟩
  have h := withdrawals_le (by norm_num) count (fun _ => 300) hspend
  simpa using h

end LeanInterp.SwarmCollusion
