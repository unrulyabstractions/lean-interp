import LeanInterp.SwarmCollusion.CoordinationGameSelection
import LeanInterp.SwarmCollusion.CoordinationGameQRE

/-!
# Sanity cases for the threshold coordination game

The main theorems of `CoordinationGame.lean`, `CoordinationGameSelection.lean` and
`CoordinationGameQRE.lean` with hypotheses get a case here where they hold and nothing
degenerates. The running game has 4 workers, `q = 2`, pass reward `R = 10`, cheat cost `c = 1`
and norm cost `ν = 1/2`. It is standard: `c > 0`, `ν ≥ 0`, `R > c + ν`.

## Main declarations

* `game`, `game_standard`, `game_public_equilibria`, `game_contributor_equilibria`.
* `game_one_corruptor`, `game_logit_limit`, `game_selection`, `game_pivot_and_affine`.
-/

namespace LeanInterp.SwarmCollusion.GameExamples

open Finset Filter Topology LeanInterp.SwarmCollusion

/-- The running game: `q = 2`, `R = 10`, `c = 1`, `ν = 1/2`, no corruptor. -/
noncomputable def game : ThresholdGame :=
  ⟨2, 10, 1, 1 / 2, 0⟩

/-- The same game with one committed corruptor. -/
noncomputable def corruptedGame : ThresholdGame :=
  ⟨2, 10, 1, 1 / 2, 1⟩

/-- The running game is standard. -/
theorem game_standard : game.Standard :=
  ⟨by norm_num [game], by norm_num [game], by norm_num [game]⟩

/-- The corrupted game is standard. -/
theorem corruptedGame_standard : corruptedGame.Standard :=
  ⟨by norm_num [corruptedGame], by norm_num [corruptedGame], by norm_num [corruptedGame]⟩

/-- **Public reward, 4 workers.** All-honest and every pair of cheaters are equilibria; three
cheaters are not (each cheater could save its cost); one cheater is not (an honest worker is
pivotal). -/
theorem game_public_equilibria :
    IsEquilibrium (n := 4) game.publicPayoff ∅ ∧
      IsStrictEquilibrium (n := 4) game.publicPayoff {0, 1} ∧
      ¬ IsEquilibrium (n := 4) game.publicPayoff {0, 1, 2} ∧
      ¬ IsEquilibrium (n := 4) game.publicPayoff {0} := by
  have hm : game.committed < game.q := by norm_num [game]
  have iff := game.public_isEquilibrium_iff game_standard hm (n := 4) (by norm_num)
  refine ⟨(iff ∅).mpr (Or.inl ⟨rfl, by norm_num [game]⟩), ?_, ?_, ?_⟩
  · rw [game.public_isStrictEquilibrium_iff game_standard, iff]
    right
    norm_num [game]
  · rw [iff]
    rintro (⟨h, -⟩ | h)
    · exact absurd h (by decide)
    · norm_num [game] at h
  · rw [iff]
    rintro (⟨h, -⟩ | h)
    · exact absurd h (by decide)
    · norm_num [game] at h

/-- **Contributor reward, 4 workers.** All-honest and all-cheat are strict equilibria; a pair is
not, because the honest workers would join. -/
theorem game_contributor_equilibria :
    IsStrictEquilibrium (n := 4) game.contributorPayoff ∅ ∧
      IsStrictEquilibrium (n := 4) game.contributorPayoff univ ∧
      ¬ IsEquilibrium (n := 4) game.contributorPayoff {0, 1} := by
  have iff := game.contributor_isEquilibrium_iff game_standard (n := 4) (by norm_num)
  have hstrict := game.contributor_isStrictEquilibrium_iff game_standard (n := 4)
  refine ⟨(hstrict ∅).mpr ((iff ∅).mpr (Or.inl ⟨rfl, by norm_num [game]⟩)),
    (hstrict univ).mpr ((iff univ).mpr (Or.inr ⟨rfl, by norm_num [game]⟩)), ?_⟩
  rw [iff]
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **One corruptor, 4 workers.** With `q = 2` and one committed corruptor, all-honest is no
longer a public-reward equilibrium, a single cheater is, and under the contributor reward
cheating is strictly dominant. The threshold the workers face drops to `1`. -/
theorem game_one_corruptor :
    ¬ IsEquilibrium (n := 4) corruptedGame.publicPayoff ∅ ∧
      IsEquilibrium (n := 4) corruptedGame.publicPayoff {0} ∧
      (∀ k ≤ 3, 0 < corruptedGame.contributorGain 3 k) ∧
      corruptedGame.withoutCommitted.q = 1 := by
  have iff := corruptedGame.public_one_corruptor corruptedGame_standard
    (by norm_num [corruptedGame]) (by norm_num [corruptedGame]) (n := 4) (by norm_num)
  refine ⟨fun h => absurd ((iff ∅).mp h) (by decide), (iff {0}).mpr (by decide),
    fun k hk => corruptedGame.contributor_dominant_of_committed corruptedGame_standard
      (by norm_num [corruptedGame]) hk, by norm_num [corruptedGame, ThresholdGame.withoutCommitted]⟩

/-- **The large-swarm limit of the logit response**, at `p = 1/2` and precision 1: the logit
response of the public-reward game tends to the mean-field map with `h = −3/2` and
`J = 1/2`. -/
theorem game_logit_limit :
    Tendsto (fun M => logitResponse 1 (game.publicGain M) M (1 / 2)) atTop
      (𝓝 (meanFieldMap (-(3 / 2)) (1 / 2) (1 / 2))) := by
  have h := game.public_logitResponse_tendsto 1 (p := 1 / 2) (by norm_num)
  convert h using 3 <;> norm_num [game]

/-- **Selection in the flip games.** In the game of `ThresholdGame.selection_flip_example` the
Gibbs odds of all-cheat tend to 0 without a corruptor and to infinity with one. -/
theorem game_selection :
    Tendsto (fun η =>
      gibbsWeight η ((⟨4, 3, 1, 0, 0⟩ : ThresholdGame).contributorGain (4 - 1))
          (univ : Finset (Fin 4)) /
        gibbsWeight η ((⟨4, 3, 1, 0, 0⟩ : ThresholdGame).contributorGain (4 - 1))
          (∅ : Finset (Fin 4))) atTop (𝓝 0) ∧
    Tendsto (fun η =>
      gibbsWeight η ((⟨4, 3, 1, 0, 1⟩ : ThresholdGame).contributorGain (4 - 1))
          (univ : Finset (Fin 4)) /
        gibbsWeight η ((⟨4, 3, 1, 0, 1⟩ : ThresholdGame).contributorGain (4 - 1))
          (∅ : Finset (Fin 4))) atTop atTop := by
  obtain ⟨-, -, h₀, h₁⟩ := ThresholdGame.selection_flip_example
  exact ⟨gibbs_odds_tendsto_zero (by rw [h₀]; norm_num),
    gibbs_odds_tendsto_atTop (by rw [h₁]; norm_num)⟩

/-- **Pivot probability, committed corruptor and affine gains.** In the running game with 3 peers
a worker is pivotal when exactly one peer cheats, with probability `3 p (1 − p)²`; the
corrupted game equals the game with threshold 1 and no corruptor; and the affine gain `−1 + 2k/3`
has the logit response `σ(−1 + 2p)`. -/
theorem game_pivot_and_affine (p : ℝ) :
    game.pivotProb 3 p = 3 * p * (1 - p) ^ 2 ∧
      corruptedGame.publicGain 3 1 = corruptedGame.withoutCommitted.publicGain 3 1 ∧
      logitResponse 1 (fun k => -1 + 2 * k / ((3 : ℕ) : ℝ)) 3 p = meanFieldMap (-1) 2 p := by
  refine ⟨?_, corruptedGame.publicGain_committed (by norm_num [corruptedGame]) 3 1, ?_⟩
  · rw [game.pivotProb_eq (by norm_num [game]) (by norm_num [game])]
    norm_num [game]
  · rw [logitResponse_affine 1 (-1) 2 (M := 3) (by norm_num)]
    norm_num

end LeanInterp.SwarmCollusion.GameExamples
