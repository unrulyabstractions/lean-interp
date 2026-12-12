import LeanInterp.SwarmCollusion.CoordinationGame

/-!
# Equilibrium selection in the threshold game: potential and logit revision

The contributor-reward game of `CoordinationGame.lean` has two strict equilibria, all-honest and
all-cheat. We ask which one noisy play selects. The draft states no such result; this file adds
it.

**Potential.** In a game where the gain from cheating is `g k` when `k` others cheat, the
function `Φ(S) = g 0 + g 1 + ⋯ + g (|S| − 1)` is an **exact potential**: a worker's change in
payoff from a unilateral switch equals the change in `Φ` (`exact_potential`).

**Logit revision.** A worker picked to revise cheats with probability `σ(η g k)`, where `η > 0`
is the **precision** (less noise for larger `η`). The **Gibbs weight** of a profile is
`exp(η Φ(S))`. It satisfies detailed balance for this revision (`gibbs_detailed_balance`). So the
Gibbs law is stationary for the dynamics that picks a worker uniformly and lets it revise. This
file proves the detailed balance identity. `CoordinationGameStationary.lean` builds the chain
and proves that the Gibbs law is its unique stationary law.

**Selection.** The Gibbs odds of all-cheat against all-honest are `exp(η Φ(all))`
(`gibbs_odds`). As the noise vanishes, they tend to infinity if `Φ(all) > 0` and to 0 if
`Φ(all) < 0` (`gibbs_odds_tendsto_atTop`, `gibbs_odds_tendsto_zero`). For the contributor reward,
`Φ(all) = R (n + m + 1 − q) − n c − n ν / 2` (`contributor_potential_all`). Each committed
corruptor adds `R`. So one corruptor can flip the selected equilibrium from all-honest to
all-cheat (`ThresholdGame.selection_flip_example`).

## Main declarations

* `gainPotential`, `exact_potential`.
* `gibbsWeight`, `gibbs_detailed_balance`, `gibbs_odds`, `gibbs_odds_tendsto_atTop`,
  `gibbs_odds_tendsto_zero`.
* `ThresholdGame.contributor_potential_all`, `ThresholdGame.selection_flip_example`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Real Filter Topology

variable {n : ℕ}

/-! ### Exact potential -/

/-- The **potential** of a game with gain `g`: `Φ(t) = g 0 + ⋯ + g (t − 1)`, a function of the
number `t` of cheating workers. -/
noncomputable def gainPotential (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range t, g j

/-- One more cheater adds `g t` to the potential. -/
theorem gainPotential_succ (g : ℕ → ℝ) (t : ℕ) :
    gainPotential g (t + 1) = gainPotential g t + g t :=
  sum_range_succ g t

/-- **The potential is exact.** If worker `i`'s gain from cheating is `g k` when `k` others
cheat, then its change in payoff from switching equals the change in the potential. -/
theorem exact_potential {u : Finset (Fin n) → Fin n → ℝ} {g : ℕ → ℝ}
    (hg : ∀ S i, u (insert i S) i - u (S.erase i) i = g (S.erase i).card)
    (S : Finset (Fin n)) (i : Fin n) :
    u (insert i S) i - u (S.erase i) i =
      gainPotential g (insert i S).card - gainPotential g (S.erase i).card := by
  rw [hg, card_insert_eq, gainPotential_succ]
  ring

/-! ### Logit revision and the Gibbs weight -/

/-- The **Gibbs weight** `exp(η Φ(|S|))` of a profile `S`, at precision `η`. -/
noncomputable def gibbsWeight (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  exp (η * gainPotential g S.card)

/-- **Detailed balance.** Worker `i` revises, with `k` other workers cheating. It switches to
cheating with probability `σ(η g k)` and to honesty with probability `σ(−η g k)`. The Gibbs
weight of the honest profile times the first equals the Gibbs weight of the cheating profile
times the second. -/
theorem gibbs_detailed_balance (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    gibbsWeight η g (S.erase i) * sigmoid (η * g (S.erase i).card) =
      gibbsWeight η g (insert i S) * sigmoid (-(η * g (S.erase i).card)) := by
  set x := η * g (S.erase i).card
  have hσ : sigmoid (-x) * exp x = sigmoid x := by
    rw [← sigmoid_mul_rexp_neg, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [gibbsWeight, gibbsWeight, card_insert_eq, gainPotential_succ, mul_add, exp_add, ← hσ]
  ring

/-- **The Gibbs odds of all-cheat against all-honest** are `exp(η Φ(n))`. -/
theorem gibbs_odds (η : ℝ) (g : ℕ → ℝ) :
    gibbsWeight η g (univ : Finset (Fin n)) / gibbsWeight η g (∅ : Finset (Fin n)) =
      exp (η * gainPotential g n) := by
  simp only [gibbsWeight, card_univ, Fintype.card_fin, card_empty, gainPotential, range_zero,
    sum_empty, mul_zero, exp_zero, div_one]

/-- **Low noise selects all-cheat when its potential is positive.** -/
theorem gibbs_odds_tendsto_atTop {g : ℕ → ℝ} (hΦ : 0 < gainPotential g n) :
    Tendsto (fun η =>
      gibbsWeight η g (univ : Finset (Fin n)) / gibbsWeight η g (∅ : Finset (Fin n))) atTop
      atTop := by
  simp_rw [gibbs_odds, mul_comm _ (gainPotential g n)]
  exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hΦ)

/-- **Low noise selects all-honest when the potential of all-cheat is negative.** -/
theorem gibbs_odds_tendsto_zero {g : ℕ → ℝ} (hΦ : gainPotential g n < 0) :
    Tendsto (fun η =>
      gibbsWeight η g (univ : Finset (Fin n)) / gibbsWeight η g (∅ : Finset (Fin n))) atTop
      (𝓝 0) := by
  simp_rw [gibbs_odds, mul_comm _ (gainPotential g n)]
  exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hΦ)

/-! ### The potential of all-cheat in the contributor game -/

namespace ThresholdGame

variable (G : ThresholdGame)

/-- The pass rewards over a growing team: `R` once for each `j < n` with `j + 1 + m ≥ q`. -/
theorem sum_passReward (hm : G.committed < G.q) (hq : G.q ≤ n + G.committed + 1) :
    ∑ j ∈ range n, G.passReward (j + 1) = G.reward * ((n : ℝ) + G.committed + 1 - G.q) := by
  have hset : (range n).filter (fun j => G.q ≤ j + 1 + G.committed) =
      Ico (G.q - 1 - G.committed) n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [passReward]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, hset, Nat.card_Ico, nsmul_eq_mul, mul_comm]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  ring

/-- The share terms over a growing team: `∑_{j < n} (1 − j/(n − 1)) = n/2` for `n ≥ 2`. -/
theorem sum_honestShare (hn : 2 ≤ n) :
    ∑ j ∈ range n, (1 - (j : ℝ) / ((n - 1 : ℕ) : ℝ)) = n / 2 := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum : ∑ j ∈ range n, (j : ℝ) = n * (n - 1) / 2 := by
    have h := sum_range_id_mul_two n
    have h' : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sum, hn1] at h'
    linarith
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div, hsum, hn1]
  field_simp
  ring

/-- **The potential of all-cheat under the contributor reward.** With `n ≥ 2` workers, `m < q`
corruptors and `q ≤ n + m + 1`: `Φ(n) = R (n + m + 1 − q) − n c − n ν / 2`. Each committed
corruptor adds `R`. -/
theorem contributor_potential_all (hn : 2 ≤ n) (hm : G.committed < G.q)
    (hq : G.q ≤ n + G.committed + 1) :
    gainPotential (G.contributorGain (n - 1)) n =
      G.reward * ((n : ℝ) + G.committed + 1 - G.q) - n * G.cheatCost - n * G.normCost / 2 := by
  have hcost : ∑ j ∈ range n, G.cost (n - 1) j = n * G.cheatCost + G.normCost * (n / 2) := by
    simp only [cost]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_honestShare hn]
  rw [gainPotential]
  simp only [contributorGain]
  rw [sum_sub_distrib, G.sum_passReward hm hq, hcost]
  ring

/-- **One corruptor flips the selected equilibrium.** Take 4 workers, `q = 4` (one part per
worker), `R = 3`, `c = 1`, `ν = 0`. Without a corruptor the potential of all-cheat is `−1`, so
low noise selects all-honest. With one committed corruptor it is `2`, so low noise selects
all-cheat. Both games are standard. -/
theorem selection_flip_example :
    let G₀ : ThresholdGame := ⟨4, 3, 1, 0, 0⟩
    let G₁ : ThresholdGame := ⟨4, 3, 1, 0, 1⟩
    G₀.Standard ∧ G₁.Standard ∧
      gainPotential (G₀.contributorGain (4 - 1)) 4 = -1 ∧
      gainPotential (G₁.contributorGain (4 - 1)) 4 = 2 := by
  intro G₀ G₁
  refine ⟨⟨by norm_num [G₀], le_refl _, by norm_num [G₀]⟩,
    ⟨by norm_num [G₁], le_refl _, by norm_num [G₁]⟩, ?_, ?_⟩
  · rw [G₀.contributor_potential_all (n := 4) (by norm_num) (by norm_num [G₀]) (by norm_num [G₀])]
    norm_num [G₀]
  · rw [G₁.contributor_potential_all (n := 4) (by norm_num) (by norm_num [G₁]) (by norm_num [G₁])]
    norm_num [G₁]

end ThresholdGame

end LeanInterp.SwarmCollusion
