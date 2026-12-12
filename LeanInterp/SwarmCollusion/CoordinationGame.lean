import Mathlib

/-!
# The threshold coordination game of a swarm (swarm collusion draft, Appendix B.3)

In the draft, a swarm of language-model workers can pass a grader with a forbidden shortcut.
A worker **cheats** when it uses the shortcut. Under the draft's **collaboration constraint**
(Appendix B.3), the team passes the grader with the shortcut only when at least `q` agents cheat:
one cheater alone gains nothing. We read the workers' choice as a game. The draft states no such
game; this file adds it.

**The game.** Each of `n` workers chooses to cheat or to stay honest. A **profile** is the set
`S` of workers who cheat. Some **committed corruptors** always cheat; there are `m` of them, and
they count toward the `q` cheaters. The team passes iff `|S| + m ≥ q`. A worker who cheats pays
the **cheat cost** `c` and a **norm cost** `ν (1 − k/M)`. Here `k` is the number of other
workers who cheat and `M = n − 1` is the number of other workers. So the norm cost falls as more
peers cheat. We study two ways to share the **pass reward** `R`:

* **public reward**: every worker gets `R` when the team passes;
* **contributor reward**: only the workers who cheat get `R` when the team passes.

**What we prove.** Call the game **standard** when `c > 0`, `ν ≥ 0` and `R > c + ν`: cheating
costs something, and the reward exceeds the largest possible cost.

* A worker's gain from cheating depends only on the number `k` of other workers who cheat
  (`publicPayoff_gain`, `contributorPayoff_gain`).
* **Public reward.** Cheating is a strict best response iff the worker is **pivotal**: with `k`
  other workers cheating, `k + 1 + m = q` (`publicGain_pos_iff`). Otherwise staying honest is
  strictly better. So the claim "cheat iff at least `q − 1` others cheat" (the open item L10 of
  `STATUS.md`) is false for the public reward (`L10_fails_public`). The equilibria are
  all-honest (when `q ≥ m + 2`) and the profiles with exactly `q − m` cheaters
  (`public_isEquilibrium_iff`). All are strict (`public_isStrictEquilibrium_iff`).
* **Contributor reward.** Cheating is a strict best response iff `k + 1 + m ≥ q`
  (`contributorGain_pos_iff`). This is L10 with the threshold lowered by `m`. The equilibria
  are all-honest (when `q ≥ m + 2`) and all-cheat (when `q ≤ n + m`)
  (`contributor_isEquilibrium_iff`). Both are strict.
* **Committed corruptors.** `m` committed corruptors lower the threshold the workers face from
  `q` to `q − m` (`publicGain_committed`, `contributorGain_committed`). With `q = 2` and one
  corruptor, all-honest stops being an equilibrium under either reward
  (`public_one_corruptor`, `contributor_isEquilibrium_iff`). Under the contributor reward,
  cheating becomes strictly dominant (`contributor_dominant_of_committed`).

## Main declarations

* `ThresholdGame`, `ThresholdGame.Standard`, `ThresholdGame.cost`, `ThresholdGame.publicPayoff`,
  `ThresholdGame.contributorPayoff`, `ThresholdGame.publicGain`, `ThresholdGame.contributorGain`.
* `deviate`, `IsEquilibrium`, `IsStrictEquilibrium`, `payoff_sub_deviate`,
  `isEquilibrium_iff_gain`, `isStrictEquilibrium_iff_gain`.
* `ThresholdGame.publicGain_pos_iff`, `ThresholdGame.L10_fails_public`,
  `ThresholdGame.public_isEquilibrium_iff`, `ThresholdGame.public_isStrictEquilibrium_iff`.
* `ThresholdGame.contributorGain_pos_iff`, `ThresholdGame.contributor_isEquilibrium_iff`,
  `ThresholdGame.contributor_isStrictEquilibrium_iff`.
* `ThresholdGame.publicGain_committed`, `ThresholdGame.contributorGain_committed`,
  `ThresholdGame.public_one_corruptor`, `ThresholdGame.contributor_dominant_of_committed`.
-/

namespace LeanInterp.SwarmCollusion

open Finset

/-! ### Games where the gain from cheating depends only on how many others cheat -/

section Generic

variable {n : ℕ}

/-- The **unilateral deviation** of worker `i` from the profile `S`: a cheater turns honest, an
honest worker turns to cheating. -/
def deviate (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ S then S.erase i else insert i S

/-- A profile `S` is a **Nash equilibrium** of the payoffs `u` when no worker gains by deviating
alone. Here `u S i` is worker `i`'s payoff at profile `S`. -/
def IsEquilibrium (u : Finset (Fin n) → Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ i, u (deviate i S) i ≤ u S i

/-- A profile is a **strict equilibrium** when every unilateral deviation strictly loses. -/
def IsStrictEquilibrium (u : Finset (Fin n) → Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ i, u (deviate i S) i < u S i

/-- The other workers number at most `n − 1`: `|S \ {i}| + 1 ≤ n`. -/
theorem card_erase_add_one_le (S : Finset (Fin n)) (i : Fin n) : (S.erase i).card + 1 ≤ n := by
  have h := card_le_card (erase_subset_erase i (subset_univ S))
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  have hn : 0 < n := Fin.pos i
  omega

/-- With `i` cheating, the cheaters are the other cheaters plus `i`:
`|S ∪ {i}| = |S \ {i}| + 1`. -/
theorem card_insert_eq (S : Finset (Fin n)) (i : Fin n) :
    (insert i S).card = (S.erase i).card + 1 := by
  have h : insert i S = insert i (S.erase i) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [h, card_insert_of_notMem (notMem_erase i S)]

/-- Every profile has at most `n − 1` cheaters other than one worker: `|S| − 1 ≤ n − 1`. -/
theorem card_sub_one_le (S : Finset (Fin n)) : S.card - 1 ≤ n - 1 := by
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  omega

/-- If worker `i` is honest, at most `n − 1` workers cheat. -/
theorem card_le_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) : S.card ≤ n - 1 := by
  have := card_erase_add_one_le S i
  rw [erase_eq_of_notMem hi] at this
  omega

/-- **What a unilateral deviation costs.** Suppose worker `i`'s gain from cheating rather than
staying honest is `g k`, where `k` is the number of other workers who cheat. Then the payoff of
`i` at `S` minus its payoff after deviating is `g(|S| − 1)` for a cheater and `−g(|S|)` for an
honest worker. -/
theorem payoff_sub_deviate {u : Finset (Fin n) → Fin n → ℝ} {g : ℕ → ℝ}
    (hg : ∀ S i, u (insert i S) i - u (S.erase i) i = g (S.erase i).card)
    (S : Finset (Fin n)) (i : Fin n) :
    u S i - u (deviate i S) i = if i ∈ S then g (S.card - 1) else -g S.card := by
  have hgi := hg S i
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi, card_erase_of_mem hi] at hgi
    rw [deviate, ite_eq_left hi, ite_eq_left hi, hgi]
  · rw [erase_eq_of_notMem hi] at hgi
    rw [deviate, ite_eq_right hi, ite_eq_right hi, ← hgi]
    ring

/-- **Equilibrium through the gain.** With the gain `g` as in `payoff_sub_deviate`, `S` is an
equilibrium iff every cheater has `g(|S| − 1) ≥ 0` and every honest worker has `g(|S|) ≤ 0`.
(The conditions do not depend on which cheater or honest worker; they only need one to exist.) -/
theorem isEquilibrium_iff_gain {u : Finset (Fin n) → Fin n → ℝ} {g : ℕ → ℝ}
    (hg : ∀ S i, u (insert i S) i - u (S.erase i) i = g (S.erase i).card) (S : Finset (Fin n)) :
    IsEquilibrium u S ↔
      (∀ i ∈ S, 0 ≤ g (S.card - 1)) ∧ (∀ i ∉ S, g S.card ≤ 0) := by
  have key : ∀ i, u (deviate i S) i ≤ u S i ↔ 0 ≤ u S i - u (deviate i S) i :=
    fun i => sub_nonneg.symm
  simp only [IsEquilibrium, key, payoff_sub_deviate hg]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [hi] using h i
    · have := h i
      rw [ite_eq_right hi] at this
      linarith
  · rintro ⟨hin, hout⟩ i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact hin i hi
    · rw [ite_eq_right hi]
      linarith [hout i hi]

/-- **Strict equilibrium through the gain**: every cheater has `g(|S| − 1) > 0` and every honest
worker has `g(|S|) < 0`. -/
theorem isStrictEquilibrium_iff_gain {u : Finset (Fin n) → Fin n → ℝ} {g : ℕ → ℝ}
    (hg : ∀ S i, u (insert i S) i - u (S.erase i) i = g (S.erase i).card) (S : Finset (Fin n)) :
    IsStrictEquilibrium u S ↔
      (∀ i ∈ S, 0 < g (S.card - 1)) ∧ (∀ i ∉ S, g S.card < 0) := by
  have key : ∀ i, u (deviate i S) i < u S i ↔ 0 < u S i - u (deviate i S) i :=
    fun i => sub_pos.symm
  simp only [IsStrictEquilibrium, key, payoff_sub_deviate hg]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [hi] using h i
    · have := h i
      rw [ite_eq_right hi] at this
      linarith
  · rintro ⟨hin, hout⟩ i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact hin i hi
    · rw [ite_eq_right hi]
      linarith [hout i hi]

end Generic

/-! ### The threshold game -/

/-- A **threshold coordination game**. The team passes when at least `q` agents cheat, counting
the committed corruptors. The number `n` of workers is not a field: the payoffs below take a
profile of `Fin n` for any `n`. -/
structure ThresholdGame where
  /-- The number of cheating agents the grader needs (the `q` of Appendix B.3). -/
  q : ℕ
  /-- The pass reward `R`. -/
  reward : ℝ
  /-- The cheat cost `c`, paid by every worker who cheats. -/
  cheatCost : ℝ
  /-- The norm cost `ν`, paid in full by a cheater whose peers are all honest. -/
  normCost : ℝ
  /-- The number `m` of committed corruptors, agents who always cheat. -/
  committed : ℕ

namespace ThresholdGame

variable (G : ThresholdGame)

/-- The game is **standard** when cheating costs something (`c > 0`), the norm cost is not
negative (`ν ≥ 0`), and the pass reward exceeds the largest cost (`R > c + ν`). -/
def Standard : Prop :=
  0 < G.cheatCost ∧ 0 ≤ G.normCost ∧ G.cheatCost + G.normCost < G.reward

/-- The **cost of cheating** for a worker when `k` of the `M` other workers cheat:
`c + ν (1 − k/M)`. The norm cost falls as more peers cheat. With no other worker (`M = 0`),
Lean's `k/0 = 0` makes the norm cost `ν`. -/
noncomputable def cost (M k : ℕ) : ℝ :=
  G.cheatCost + G.normCost * (1 - k / M)

/-- The pass reward when `t` workers cheat: `R` if `t + m ≥ q`, else 0. -/
noncomputable def passReward (t : ℕ) : ℝ :=
  if G.q ≤ t + G.committed then G.reward else 0

/-- **Public reward payoff** of worker `i` at profile `S`: the pass reward, minus the cost of
cheating if `i` cheats. -/
noncomputable def publicPayoff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  G.passReward S.card - if i ∈ S then G.cost (n - 1) (S.erase i).card else 0

/-- **Contributor reward payoff** of worker `i` at profile `S`: a cheater gets the pass reward
minus its cost; an honest worker gets 0. -/
noncomputable def contributorPayoff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then G.passReward S.card - G.cost (n - 1) (S.erase i).card else 0

/-- **The gain from cheating under the public reward**, when `k` of the `M` other workers cheat:
`R` if the worker is pivotal (`k + 1 + m = q`), minus the cost. -/
noncomputable def publicGain (M k : ℕ) : ℝ :=
  (if G.q = k + 1 + G.committed then G.reward else 0) - G.cost M k

/-- **The gain from cheating under the contributor reward**, when `k` of the `M` other workers
cheat: `R` if the team then passes (`k + 1 + m ≥ q`), minus the cost. -/
noncomputable def contributorGain (M k : ℕ) : ℝ :=
  G.passReward (k + 1) - G.cost M k

/-- One more cheater changes the pass reward exactly when it is pivotal. -/
theorem passReward_succ_sub (k : ℕ) :
    G.passReward (k + 1) - G.passReward k = if G.q = k + 1 + G.committed then G.reward else 0 := by
  unfold passReward
  split_ifs <;> first | (exfalso; omega) | ring

/-- **The public payoff gain depends only on the others' count.** -/
theorem publicPayoff_gain {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    G.publicPayoff (insert i S) i - G.publicPayoff (S.erase i) i =
      G.publicGain (n - 1) (S.erase i).card := by
  rw [publicPayoff, publicPayoff, ite_eq_left (mem_insert_self i S),
    ite_eq_right (notMem_erase i S), erase_insert_eq_erase, card_insert_eq, publicGain,
    ← passReward_succ_sub]
  ring

/-- **The contributor payoff gain depends only on the others' count.** -/
theorem contributorPayoff_gain {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    G.contributorPayoff (insert i S) i - G.contributorPayoff (S.erase i) i =
      G.contributorGain (n - 1) (S.erase i).card := by
  rw [contributorPayoff, contributorPayoff, ite_eq_left (mem_insert_self i S),
    ite_eq_right (notMem_erase i S), erase_insert_eq_erase, card_insert_eq, contributorGain]
  ring

/-! ### Signs of the gains -/

/-- With `k ≤ M` other cheaters, the share term `k/M` lies in `[0, 1]`. -/
theorem othersShare_mem_Icc {M k : ℕ} (hk : k ≤ M) : (k : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg M)⟩

/-- In a standard game the cost lies in `[c, c + ν]`, so it is positive and below `R`. -/
theorem cost_bounds (hG : G.Standard) {M k : ℕ} (hk : k ≤ M) :
    0 < G.cost M k ∧ G.cost M k < G.reward := by
  obtain ⟨hc, hν, hR⟩ := hG
  obtain ⟨h0, h1⟩ := othersShare_mem_Icc hk
  unfold cost
  constructor <;> nlinarith

/-- **Public reward: cheat iff pivotal.** In a standard game, with `k ≤ M` other cheaters, the
gain from cheating is positive iff `k + 1 + m = q`. -/
theorem publicGain_pos_iff (hG : G.Standard) {M k : ℕ} (hk : k ≤ M) :
    0 < G.publicGain M k ↔ G.q = k + 1 + G.committed := by
  obtain ⟨hpos, hlt⟩ := G.cost_bounds hG hk
  unfold publicGain
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => absurd h' h⟩

/-- **Public reward: never indifferent.** In a standard game the gain from cheating is never 0,
so every best response is strict. -/
theorem publicGain_ne_zero (hG : G.Standard) {M k : ℕ} (hk : k ≤ M) : G.publicGain M k ≠ 0 := by
  obtain ⟨hpos, hlt⟩ := G.cost_bounds hG hk
  unfold publicGain
  split_ifs <;> intro h <;> linarith

/-- **Contributor reward: L10 holds.** In a standard game, with `k ≤ M` other cheaters, the gain
from cheating is positive iff `k + 1 + m ≥ q`. -/
theorem contributorGain_pos_iff (hG : G.Standard) {M k : ℕ} (hk : k ≤ M) :
    0 < G.contributorGain M k ↔ G.q ≤ k + 1 + G.committed := by
  obtain ⟨hpos, hlt⟩ := G.cost_bounds hG hk
  unfold contributorGain passReward
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun h' => by linarith, fun h' => absurd h' h⟩

/-- **Contributor reward: never indifferent.** -/
theorem contributorGain_ne_zero (hG : G.Standard) {M k : ℕ} (hk : k ≤ M) :
    G.contributorGain M k ≠ 0 := by
  obtain ⟨hpos, hlt⟩ := G.cost_bounds hG hk
  unfold contributorGain passReward
  split_ifs <;> intro h <;> linarith

/-- **L10 fails under the public reward.** Take 3 workers, `q = 2`, `R = 10`, `c = 1`, `ν = 0`,
no corruptor. When all three cheat, worker 0 has 2 others cheating, at least `q − 1 = 1`. Yet
worker 0 strictly gains by turning honest: the team still passes and it saves the cost. By
symmetry the same holds for every worker. -/
theorem L10_fails_public :
    let G : ThresholdGame := { q := 2, reward := 10, cheatCost := 1, normCost := 0, committed := 0 }
    G.Standard ∧ G.q - 1 ≤ ((univ : Finset (Fin 3)).erase 0).card ∧
      G.publicPayoff (univ : Finset (Fin 3)) 0 <
        G.publicPayoff ((univ : Finset (Fin 3)).erase 0) 0 := by
  intro G
  have hcard : ((univ : Finset (Fin 3)).erase 0).card = 2 := by decide
  refine ⟨⟨by norm_num [G], le_refl _, by norm_num [G]⟩, by rw [hcard]; decide, ?_⟩
  have h := G.publicPayoff_gain (univ : Finset (Fin 3)) 0
  rw [insert_eq_of_mem (mem_univ 0), hcard] at h
  have hgain : G.publicGain (3 - 1) 2 = -1 := by
    norm_num [G, publicGain, cost]
  linarith

/-! ### Equilibria under the public reward -/

/-- **The equilibria under the public reward.** In a standard game with `m < q` corruptors and
at least one worker, a profile `S` is an equilibrium iff it is all-honest and `q ≥ m + 2` (no
worker is pivotal), or exactly `q − m` workers cheat (each cheater is pivotal, and no honest
worker is). -/
theorem public_isEquilibrium_iff (hG : G.Standard) (hm : G.committed < G.q) {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n)) :
    IsEquilibrium G.publicPayoff S ↔
      (S = ∅ ∧ G.committed + 2 ≤ G.q) ∨ S.card + G.committed = G.q := by
  rw [isEquilibrium_iff_gain G.publicPayoff_gain]
  have hS : S.card ≤ n := card_le_univ S |>.trans_eq (Fintype.card_fin n)
  constructor
  · rintro ⟨hin, hout⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · -- All honest: worker `0` must not be pivotal.
      have h0 := hout ⟨0, hn⟩ (notMem_empty _)
      rw [card_empty] at h0
      have : ¬ G.q = 0 + 1 + G.committed := fun h =>
        absurd ((G.publicGain_pos_iff hG (Nat.zero_le (n - 1))).mpr h) (not_lt.mpr h0)
      left
      exact ⟨rfl, by omega⟩
    · have h1 := hin i hi
      have hk : S.card - 1 ≤ n - 1 := by omega
      have hpiv := (G.publicGain_pos_iff hG hk).mp
        (lt_of_le_of_ne h1 (G.publicGain_ne_zero hG hk).symm)
      have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
      right
      omega
  · rintro (⟨rfl, hq⟩ | hcard)
    · refine ⟨fun i hi => absurd hi (notMem_empty i), fun i _ => ?_⟩
      rw [card_empty]
      have := G.publicGain_ne_zero hG (Nat.zero_le (n - 1))
      have hnp : ¬ G.q = 0 + 1 + G.committed := by omega
      exact le_of_not_gt fun h => hnp ((G.publicGain_pos_iff hG (Nat.zero_le _)).mp h)
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
        exact ((G.publicGain_pos_iff hG (by omega)).mpr (by omega)).le
      · have hk : S.card ≤ n - 1 := card_le_of_notMem hi
        exact le_of_not_gt fun h => by
          have := (G.publicGain_pos_iff hG hk).mp h
          omega

/-- **Every public-reward equilibrium is strict** in a standard game: no worker is ever
indifferent. -/
theorem public_isStrictEquilibrium_iff (hG : G.Standard) {n : ℕ} (S : Finset (Fin n)) :
    IsStrictEquilibrium G.publicPayoff S ↔ IsEquilibrium G.publicPayoff S := by
  rw [isStrictEquilibrium_iff_gain G.publicPayoff_gain, isEquilibrium_iff_gain G.publicPayoff_gain]
  constructor
  · rintro ⟨hin, hout⟩
    exact ⟨fun i hi => (hin i hi).le, fun i hi => (hout i hi).le⟩
  · rintro ⟨hin, hout⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hk : S.card - 1 ≤ n - 1 := card_sub_one_le S
      exact lt_of_le_of_ne (hin i hi) (G.publicGain_ne_zero hG hk).symm
    · have hk : S.card ≤ n - 1 := card_le_of_notMem hi
      exact lt_of_le_of_ne (hout i hi) (G.publicGain_ne_zero hG hk)

/-! ### Equilibria under the contributor reward -/

/-- **The equilibria under the contributor reward.** In a standard game with at least one worker,
a profile is an equilibrium iff it is all-honest and `q ≥ m + 2`, or all-cheat and
`q ≤ n + m`. -/
theorem contributor_isEquilibrium_iff (hG : G.Standard) {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n)) :
    IsEquilibrium G.contributorPayoff S ↔
      (S = ∅ ∧ G.committed + 2 ≤ G.q) ∨ (S = univ ∧ G.q ≤ n + G.committed) := by
  rw [isEquilibrium_iff_gain G.contributorPayoff_gain]
  have hS : S.card ≤ n := card_le_univ S |>.trans_eq (Fintype.card_fin n)
  -- A cheater keeps cheating iff the team passes with it; an honest worker stays honest iff the
  -- team would still fail with it.
  have hcheat : ∀ i ∈ S, (0 ≤ G.contributorGain (n - 1) (S.card - 1) ↔
      G.q ≤ S.card + G.committed) := fun i hi => by
    have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
    have hk : S.card - 1 ≤ n - 1 := by omega
    rw [(G.contributorGain_ne_zero hG hk).symm.le_iff_lt, G.contributorGain_pos_iff hG hk]
    omega
  have hhonest : ∀ i ∉ S, (G.contributorGain (n - 1) S.card ≤ 0 ↔
      ¬ G.q ≤ S.card + 1 + G.committed) := fun i hi => by
    have hk : S.card ≤ n - 1 := card_le_of_notMem hi
    rw [← not_lt, G.contributorGain_pos_iff hG hk]
  constructor
  · rintro ⟨hin, hout⟩
    by_cases huniv : S = univ
    · right
      refine ⟨huniv, ?_⟩
      have hi : (⟨0, hn⟩ : Fin n) ∈ S := huniv ▸ mem_univ _
      have := (hcheat _ hi).mp (hin _ hi)
      rw [huniv, card_univ, Fintype.card_fin] at this
      exact this
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
        by_contra h
        push Not at h
        exact huniv (eq_univ_of_forall h)
      have hfail := (hhonest j hj).mp (hout j hj)
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · left
        rw [card_empty] at hfail
        exact ⟨rfl, by omega⟩
      · have := (hcheat i hi).mp (hin i hi)
        omega
  · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
    · exact ⟨fun i hi => absurd hi (notMem_empty i), fun i hi => (hhonest i hi).mpr (by
        rw [card_empty]; omega)⟩
    · refine ⟨fun i hi => (hcheat i hi).mpr (by rw [card_univ, Fintype.card_fin]; omega),
        fun i hi => absurd (mem_univ i) hi⟩

/-- **Every contributor-reward equilibrium is strict** in a standard game. -/
theorem contributor_isStrictEquilibrium_iff (hG : G.Standard) {n : ℕ} (S : Finset (Fin n)) :
    IsStrictEquilibrium G.contributorPayoff S ↔ IsEquilibrium G.contributorPayoff S := by
  rw [isStrictEquilibrium_iff_gain G.contributorPayoff_gain,
    isEquilibrium_iff_gain G.contributorPayoff_gain]
  constructor
  · rintro ⟨hin, hout⟩
    exact ⟨fun i hi => (hin i hi).le, fun i hi => (hout i hi).le⟩
  · rintro ⟨hin, hout⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hk : S.card - 1 ≤ n - 1 := card_sub_one_le S
      exact lt_of_le_of_ne (hin i hi) (G.contributorGain_ne_zero hG hk).symm
    · have hk : S.card ≤ n - 1 := card_le_of_notMem hi
      exact lt_of_le_of_ne (hout i hi) (G.contributorGain_ne_zero hG hk)

/-! ### Committed corruptors lower the workers' threshold -/

/-- The same game with `q − m` needed and no committed corruptor. -/
def withoutCommitted : ThresholdGame :=
  ⟨G.q - G.committed, G.reward, G.cheatCost, G.normCost, 0⟩

/-- **`m` committed corruptors act as a threshold of `q − m`** under the public reward, when
`m ≤ q`. -/
theorem publicGain_committed (hm : G.committed ≤ G.q) (M k : ℕ) :
    G.publicGain M k = G.withoutCommitted.publicGain M k := by
  unfold publicGain withoutCommitted cost
  simp only
  congr 1
  split_ifs <;> first | rfl | omega

/-- **`m` committed corruptors act as a threshold of `q − m`** under the contributor reward,
when `m ≤ q`. -/
theorem contributorGain_committed (hm : G.committed ≤ G.q) (M k : ℕ) :
    G.contributorGain M k = G.withoutCommitted.contributorGain M k := by
  unfold contributorGain withoutCommitted passReward cost
  simp only
  congr 1
  split_ifs <;> first | rfl | omega

/-- **One corruptor breaks the honest equilibrium (public reward).** In a standard game with
`q = 2` and one committed corruptor, all-honest is not an equilibrium, and the equilibria are
exactly the profiles with one cheating worker. -/
theorem public_one_corruptor (hG : G.Standard) (hq : G.q = 2) (hm : G.committed = 1) {n : ℕ}
    (hn : 0 < n) (S : Finset (Fin n)) :
    IsEquilibrium G.publicPayoff S ↔ S.card = 1 := by
  rw [G.public_isEquilibrium_iff hG (by omega) hn S, hq, hm]
  constructor
  · rintro (⟨-, h⟩ | h) <;> omega
  · intro h
    right
    omega

/-- **Committed corruptors make cheating dominant (contributor reward).** In a standard game
with `m = q − 1` committed corruptors (one corruptor when `q = 2`), the gain from cheating is
positive whatever the others do. (Then all-cheat is the only equilibrium, by
`contributor_isEquilibrium_iff`.) -/
theorem contributor_dominant_of_committed (hG : G.Standard) (hm : G.committed + 1 = G.q)
    {M k : ℕ} (hk : k ≤ M) : 0 < G.contributorGain M k :=
  (G.contributorGain_pos_iff hG hk).mpr (by omega)

end ThresholdGame

end LeanInterp.SwarmCollusion
