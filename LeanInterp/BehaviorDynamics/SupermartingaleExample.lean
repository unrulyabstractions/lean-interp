import LeanInterp.BehaviorDynamics.SupermartingaleDiversity

/-!
# Diversity along two fair coin flips

Two concrete checks of `SupermartingaleDiversity.lean` on two fair coin flips, with the
characterization "both heads" against "not both heads" (`bothHeadsAxes`).

* `twoFlips_expected_giniSimpson`: the expected Gini-Simpson index of the pull is `3/8`, `1/4`
  and `0` at times `0`, `1` and `2`. It falls strictly at each step
  (`twoFlips_giniSimpson_strict`).
* `twoFlips_giniSimpson_rises_on_heads`: on a single text the index can rise. After a first
  head it goes from `3/8` to `1/2`. Only the expectation must fall.
* `concave_hypotheses_nondegenerate`: every hypothesis of `concave_isSupermartingale` holds here
  for Shannon entropy, and the pull moves.
* `profileEntropy_not_supermartingale`: **a counterexample.** Without a one-hot
  characterization the entropy of the behavior profile can rise in expectation. Normalizing the
  pull destroys the martingale property.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real PrefixFiltration LeanInterp.Homogenization

/-! ### The pull of "both heads" -/

section TwoFlipsPull

/-- At time `1` the cell of a text holds the two texts with the same first flip. -/
theorem twoFlips_cell_one (y : TwoFlips) :
    twoFlipsFiltration.cell 1 y = {(y.1, true), (y.1, false)} := by
  ext ⟨a, b⟩
  rw [mem_cell, mem_insert, mem_singleton]
  obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> simp [twoFlipsFiltration]

/-- At time `0` the pull is the prompt's default `(1/4, 3/4)`. -/
theorem twoFlips_pull_zero (y : TwoFlips) :
    pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 y = ![1 / 4, 3 / 4] := by
  obtain ⟨hP, hP1, hroot, -, -, hdefault⟩ := budgets_hypotheses
  rw [pullProcess_zero hroot hP1, hdefault]

/-- At time `1` the pull is `(1/2, 1/2)` after a head and `(0, 1)` after a tail. -/
theorem twoFlips_pull_one (y : TwoFlips) :
    pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 y
      = if y.1 then ![1 / 2, 1 / 2] else ![0, 1] := by
  funext i
  obtain ⟨a, b⟩ := y
  have hne : ((a, true) : TwoFlips) ≠ (a, false) := by simp
  simp only [pullProcess, condExp, twoFlips_cell_one, sum_pair hne]
  -- Each case averages the two scores of the cell: `(1/2, 1/2)` after a head, `(0, 1)` after
  -- a tail.
  cases a <;> fin_cases i <;>
    simp [bothHeadsAxes, flipsWinner] <;> norm_num

/-- At time `2` the pull is one-hot, so its Gini-Simpson index is `0`. -/
theorem twoFlips_giniSimpson_two (y : TwoFlips) :
    giniSimpson (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 2 y) = 0 := by
  obtain ⟨hP, -, -, hB, hone, -⟩ := budgets_hypotheses
  rw [pullProcess_terminal hP hB y, giniSimpson]
  simp only [hone.score_sq, hone.sum_score, sub_self]

/-- **The expected Gini-Simpson index along two fair flips** is `3/8`, then `1/4`, then `0`. -/
theorem twoFlips_expected_giniSimpson :
    ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 y) = 3 / 8 ∧
      ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 y) = 1 / 4 ∧
      ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 2 y) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [twoFlips_pull_zero, giniSimpson, Fin.sum_univ_two]
    simp
    norm_num
  · simp only [twoFlips_pull_one, Fintype.sum_prod_type]
    simp [giniSimpson, Fin.sum_univ_two]
    norm_num
  · simp only [twoFlips_giniSimpson_two, mul_zero, sum_const_zero]

/-- **The expected Gini-Simpson index falls strictly at both steps.** Both steps fork. -/
theorem twoFlips_giniSimpson_strict :
    ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 2 y) <
      ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 y) ∧
    ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 y) <
      ∑ y : TwoFlips, 1 / 4 * giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 y) := by
  obtain ⟨h0, h1, h2⟩ := twoFlips_expected_giniSimpson
  rw [h0, h1, h2]
  norm_num

/-- **On one text the diversity can rise.** After a first head the Gini-Simpson index of the pull
goes from `3/8` up to `1/2`. The supermartingale property bounds only the expectation. -/
theorem twoFlips_giniSimpson_rises_on_heads :
    giniSimpson (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 (true, true))
      < giniSimpson
        (pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 (true, true)) := by
  rw [twoFlips_pull_zero, twoFlips_pull_one]
  simp [giniSimpson, Fin.sum_univ_two]
  norm_num

/-- **The hypotheses of conditional Jensen hold in a non-degenerate case.** On two fair flips:
full support, every axis of the pull a martingale, the pull in the nonnegative vectors, Shannon
entropy concave there, and a pull that moves between times `0` and `1`. So Result 1 is not
vacuous. -/
theorem concave_hypotheses_nondegenerate :
    (∀ _y : TwoFlips, (0 : ℝ) < 1 / 4) ∧
      (∀ i, IsMartingale twoFlipsFiltration (fun _ => 1 / 4) fun t y =>
        pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes t y i) ∧
      (∀ t y, pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes t y ∈
        {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i}) ∧
      ConcaveOn ℝ {q : Fin 2 → ℝ | ∀ i, 0 ≤ q i} (shannonEntropy (A := Fin 2)) ∧
      pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 1 (true, true) ≠
        pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 (true, true) := by
  have hP : ∀ _y : TwoFlips, (0 : ℝ) < 1 / 4 := fun _ => by norm_num
  refine ⟨hP, pull_axes_isMartingale hP, fun t y i => pullProcess_nonneg hP t y i,
    concaveOn_shannonEntropy, ?_⟩
  rw [twoFlips_pull_zero, twoFlips_pull_one]
  intro h
  have := congrFun h 0
  norm_num at this

end TwoFlipsPull

/-! ### Counterexample: the profile entropy needs a one-hot characterization -/

section ProfileCounterexample

/-- **A characterization that is not one-hot.** A first head scores `(1, 0)`. A first tail
scores `(1/14, 1/14)`: both axes weakly present. The value `1/14` makes the prompt's profile
`(15/16, 1/16)`, with low entropy, while a tail has the uniform profile. -/
noncomputable def firstFlipAxes : BehaviorCharacterization TwoFlips 2 where
  score y := if y.1 then ![1, 0] else ![1 / 14, 1 / 14]
  score_mem y i := by
    cases y.1 <;> fin_cases i <;> simp <;> norm_num

/-- The first flip fixes the scores, so they are known at time `1`. -/
theorem firstFlipAxes_known (i : Fin 2) :
    twoFlipsFiltration.Known 1 fun z => firstFlipAxes.score z i := fun y z h => by
  have hpre : ((y.1, false) : TwoFlips) = (z.1, false) := h
  have h1 : y.1 = z.1 := (Prod.mk.inj hpre).1
  simp only [firstFlipAxes, h1]

/-- At time `1` the pull of `firstFlipAxes` is the score itself. -/
theorem firstFlip_pull_one (y : TwoFlips) :
    pullProcess twoFlipsFiltration (fun _ => 1 / 4) firstFlipAxes 1 y = firstFlipAxes.score y :=
  pullProcess_terminal (fun _ => by norm_num) firstFlipAxes_known y

/-- At time `0` the pull of `firstFlipAxes` is `(15/28, 1/28)`. -/
theorem firstFlip_pull_zero (y : TwoFlips) :
    pullProcess twoFlipsFiltration (fun _ => 1 / 4) firstFlipAxes 0 y = ![15 / 28, 1 / 28] := by
  rw [pullProcess_zero (fun _ _ => rfl) (by simp [Fintype.card_prod])]
  funext i
  fin_cases i <;> simp [promptDefault, firstFlipAxes, Fintype.sum_prod_type] <;> norm_num

/-- The profile of `(15/28, 1/28)` is `(15/16, 1/16)`, with entropy below `ln 2 / 2`. -/
theorem profileEntropy_start_lt : profileEntropy ![(15 / 28 : ℝ), 1 / 28] < log 2 / 2 := by
  have hlog16 : log (1 / 16 : ℝ) = -(4 * log 2) := by
    rw [one_div, log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  have hlow : -(1 / 15 : ℝ) ≤ log (15 / 16) := by
    have h := one_sub_inv_le_log_of_pos (x := (15 / 16 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlog2 := log_two_gt_d9
  -- `H ≤ (ln 2) / 4 + 1/16 < (ln 2) / 2`, since `ln 2 > 1/4`.
  have hentropy : profileEntropy ![(15 / 28 : ℝ), 1 / 28]
      = -(15 / 16) * log (15 / 16) - 1 / 16 * log (1 / 16) := by
    simp only [profileEntropy, profile, shannonEntropy, Fin.sum_univ_two, negMulLog]
    norm_num
    ring
  rw [hentropy, hlog16]
  nlinarith

/-- The two scores have profile entropies `0` and `ln 2`. -/
theorem firstFlip_profileEntropy_end (y : TwoFlips) :
    profileEntropy (firstFlipAxes.score y) = if y.1 then 0 else log 2 := by
  obtain ⟨a, b⟩ := y
  cases a
  · simp only [firstFlipAxes, profileEntropy, profile, shannonEntropy, Fin.sum_univ_two,
      negMulLog]
    norm_num
    rw [one_div, log_inv]
    ring
  · simp [firstFlipAxes, profileEntropy, profile, shannonEntropy, Fin.sum_univ_two]

/-- **Counterexample: without one-hot axes, the profile entropy is not a supermartingale.**
Take two fair flips and `firstFlipAxes`. All standing hypotheses hold: full support, one prompt,
scores fixed at time `1`. The characterization is not one-hot. The profile entropy starts below
`ln 2 / 2` and has expectation `ln 2 / 2` after the first flip, so it rises in expectation. The
pull is a martingale, but its normalization is not. -/
theorem profileEntropy_not_supermartingale :
    ¬ IsOneHot firstFlipAxes ∧
      ¬ IsSupermartingale twoFlipsFiltration (fun _ => 1 / 4) fun t y =>
        profileEntropy (pullProcess twoFlipsFiltration (fun _ => 1 / 4) firstFlipAxes t y) := by
  refine ⟨fun hone => ?_, fun hsuper => ?_⟩
  · obtain ⟨j, hj⟩ := hone (false, false)
    have h0 := congrFun hj 0
    have h1 := congrFun hj 1
    fin_cases j <;> simp [firstFlipAxes] at h0 h1
  · have hstep := hsuper.expect_succ_le (fun _ => by norm_num) 0
    simp only [zero_add, firstFlip_pull_one, firstFlip_pull_zero,
      firstFlip_profileEntropy_end, Fintype.sum_prod_type] at hstep
    have hstart := profileEntropy_start_lt
    norm_num at hstep
    linarith

end ProfileCounterexample

end LeanInterp.BehaviorDynamics
