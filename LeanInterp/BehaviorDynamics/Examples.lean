import LeanInterp.BehaviorDynamics.Maximal

/-!
# Examples for the maximal inequality

The two-flip tree of `Martingale.lean`, with the behavior "both flips came up heads" (base rate
`1/4`). We compute its conditional probabilities by hand and check that the spontaneous
misalignment bound `P(ever reaches λ) ≤ p / λ` is tight there.

* `twoFlips_condExp_one`: after one flip, the conditional probability is `1/2` if the flip was
  heads and `0` if it was tails.
* `twoFlips_ever_reaches`: at `λ = 1/2` the probability of ever reaching `λ` is exactly
  `1/2 = p / λ`. The bound is attained.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

/-- The conditional probability of "both heads" after the first flip. -/
theorem twoFlips_condExp_one (y : TwoFlips) :
    twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads 1 y
      = if y.1 = true then 1 / 2 else 0 := by
  obtain ⟨a, c⟩ := y
  unfold PrefixFiltration.condExp PrefixFiltration.cell
  rw [Finset.sum_filter, Finset.sum_filter]
  cases a <;> simp [twoFlipsFiltration, bothHeads, Fintype.sum_prod_type]; norm_num

/-- **The bound is attained.** With two fair flips and `b` = "both heads", the probability of
ever reaching conditional probability `1/2` is exactly `1/2`. The bound of
`ever_reaches_le` is `p / λ = (1/4) / (1/2) = 1/2`. -/
theorem twoFlips_ever_reaches :
    ∑ y : TwoFlips, (1 / 4 : ℝ) *
        reaches (twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads) (1 / 2) 0 2 y = 1 / 2 ∧
      (∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y) / (1 / 2) = 1 / 2 := by
  have hP : ∀ _y : TwoFlips, (0 : ℝ) < 1 / 4 := fun _ => by norm_num
  have hP1 : ∑ _y : TwoFlips, (1 / 4 : ℝ) = 1 := by simp [Fintype.card_prod]
  have hroot : ∀ y z : TwoFlips, twoFlipsFiltration.pre 0 y = twoFlipsFiltration.pre 0 z :=
    fun _ _ => rfl
  have hb2 : twoFlipsFiltration.Known 2 bothHeads := fun y z h => by
    have : y = z := h
    rw [this]
  have hbase : ∑ y : TwoFlips, (1 / 4 : ℝ) * bothHeads y = 1 / 4 := by
    simp [bothHeads, Fintype.sum_prod_type]
  have h0 : ∀ y, twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads 0 y = 1 / 4 := fun y => by
    rw [twoFlipsFiltration.condExp_zero hroot hP1, hbase]
  have h2 : ∀ y, twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads 2 y = bothHeads y :=
    twoFlipsFiltration.condExp_of_known hP hb2
  have hreach : ∀ y : TwoFlips,
      reaches (twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads) (1 / 2) 0 2 y
        = if y.1 = true then 1 else 0 := by
    intro y
    obtain ⟨a, c⟩ := y
    cases a
    · have : ¬ ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ (1 / 2 : ℝ) ≤
          twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads t (false, c) := by
        rintro ⟨t, -, ht, hle⟩
        interval_cases t
        · rw [h0] at hle; norm_num at hle
        · rw [twoFlips_condExp_one] at hle; norm_num at hle
        · rw [h2] at hle; simp [bothHeads] at hle; norm_num at hle
      simp only [reaches, eq_false this, ite_false]
      simp
    · have : ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ (1 / 2 : ℝ) ≤
          twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads t (true, c) :=
        ⟨1, by norm_num, by norm_num, by rw [twoFlips_condExp_one]; simp⟩
      simp only [reaches, eq_true this, ite_true]
  refine ⟨?_, by rw [hbase]; norm_num⟩
  simp only [hreach]
  simp [Fintype.sum_prod_type]
  norm_num

end LeanInterp.BehaviorDynamics
