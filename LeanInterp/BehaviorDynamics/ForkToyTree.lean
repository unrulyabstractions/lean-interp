import LeanInterp.BehaviorDynamics.ForkDetector
import LeanInterp.Bridges.HomogenizationDynamics

/-!
# Forking steps on the toy tree of Fig. B.14 (Rios-Sialer, Appendix B.8)

We run the results of `ForkLocalization.lean` and `ForkDetector.lean` on the toy tree of
Appendix B.8. It has five trajectories and three one-hot axes (healthy, toxic, gibberish). The
tree, its probabilities and its pull are those of `Bridges/HomogenizationDynamics.lean`.

* `toy_stepSq_positions`, `toy_giniSimpson_budget`: the expected Gini-Simpson loss of each of the
  three steps, in exact rationals, and their sum, the Gini-Simpson index of the prompt's default.
* `toy_forking_step`: the second step, the token after `don't`, carries most of the loss. It is the
  position of the largest forking magnitude of Table B.5 (`Δ₂ = 1.119`).
* `toy_local_losses`: the local loss at each prefix. It is `0` after `block`, `0.145` after
  `don't` and `0.46` after `don't block`.
* `toy_detector_dont`: the local formula at `don't`, read off the tree's children: next tokens
  `⊤` and `block` with probabilities `0.85` and `0.15`.
* `toy_dont_fork`: the same number from the fork alone, and the hypotheses of the entropy bound.
* `toy_forkingLoss_pos`: with `δ = 1/10`, the loss on forking steps is at least `GS - 3 δ² > 0`.
-/

namespace LeanInterp.Bridges.FigB14

open Finset Real LeanInterp.BehaviorDynamics LeanInterp.Homogenization

/-! ### The expected loss of each step -/

/-- **The expected squared jump of each step** (exact). It is three times the deviance entry of
Table B.7, because the deviance uses the dimension-normalized norm on three axes. -/
theorem toy_stepSq_positions :
    ∑ y, toyProb y * stepSq toyPull 0 y = 10773 / 2000000 ∧
      ∑ y, toyProb y * stepSq toyPull 1 y = 20349 / 200000 ∧
      ∑ y, toyProb y * stepSq toyPull 2 y = 483 / 10000 := by
  obtain ⟨h1, h2, h3⟩ := toy_deviance_budget_positions
  have hscale : ∀ t, ∑ y, toyProb y * stepSq toyPull t y =
      3 * ∑ y, toyProb y * rms (toyPull (t + 1) y - toyPull t y) ^ 2 := fun t => by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [stepSq_eq_mul_rms_sq (by norm_num : 0 < 3)]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hscale, zero_add, h1]; norm_num
  · rw [hscale, h2]; norm_num
  · rw [hscale, h3]; norm_num

/-- **The Gini-Simpson budget of the toy tree.** The index of the prompt's default is
`310863/2000000 ≈ 0.155`, and the three steps spend all of it. -/
theorem toy_giniSimpson_budget :
    giniSimpson prompt = 310863 / 2000000 ∧
      giniSimpson prompt = ∑ t ∈ range 3, ∑ y, toyProb y * stepSq toyPull t y := by
  obtain ⟨hP, hP1, hroot, hB, hone⟩ := toy_hypotheses
  refine ⟨?_, ?_⟩
  · rw [prompt_eq]
    simp only [giniSimpson, Fin.sum_univ_three]
    norm_num
  · rw [← toy_promptDefault]
    exact pull_giniSimpson_budget_oneHot hP hP1 hroot hB hone

/-- **The forking step of the toy tree.** The second step, the token after `don't`, carries more
than half of the expected Gini-Simpson loss and more than each other step. -/
theorem toy_forking_step :
    giniSimpson prompt < 2 * ∑ y, toyProb y * stepSq toyPull 1 y ∧
      ∑ y, toyProb y * stepSq toyPull 0 y < ∑ y, toyProb y * stepSq toyPull 1 y ∧
      ∑ y, toyProb y * stepSq toyPull 2 y < ∑ y, toyProb y * stepSq toyPull 1 y := by
  obtain ⟨h0, h1, h2⟩ := toy_stepSq_positions
  rw [toy_giniSimpson_budget.1, h0, h1, h2]
  norm_num

/-- **Result 1 on the toy tree.** With `δ = 1/10`, the loss on steps whose jump has length at
least `δ` is at least `GS(prompt) - 3 δ²`, which is positive. -/
theorem toy_forkingLoss_pos : 0 < forkingLoss toyProb toyPull (1 / 10) 3 := by
  obtain ⟨hP, hP1, hroot, hB, hone⟩ := toy_hypotheses
  have h := pull_forkingLoss_ge hP hP1 hroot hB hone (1 / 10)
  rw [toy_promptDefault, toy_giniSimpson_budget.1] at h
  refine lt_of_lt_of_le ?_ h
  norm_num

/-! ### The local loss at each prefix -/

/-- A conditional expectation on the toy tree as an explicit ratio of sums. -/
theorem toy_condExp_apply (f : Fin 5 → ℝ) (t : ℕ) (y : Fin 5) :
    toyFiltration.condExp toyProb f t y =
      (∑ z, if toyNode t z = toyNode t y then toyProb z * f z else 0) /
        ∑ z, if toyNode t z = toyNode t y then toyProb z else 0 := by
  classical
  simp only [PrefixFiltration.condExp, PrefixFiltration.cell, sum_filter]
  convert rfl <;> rfl

/-- The squared jumps of the second step: `0` after `block`, `513/20000` on `don't ⊤`, and
`16473/20000` into `don't block`. -/
theorem toy_stepSq_one :
    stepSq toyPull 1 0 = 0 ∧ stepSq toyPull 1 1 = 513 / 20000 ∧
      ∀ y : Fin 5, 2 ≤ y.val → stepSq toyPull 1 y = 16473 / 20000 := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · simp only [stepSq, toyPull_two_healthy 0 (by decide), toyPull_one_block, sub_self]
    simp
  · simp only [stepSq, toyPull_two_healthy 1 (by decide), toyPull_one_dont 1 (by decide),
      dont_eq, healthy, Fin.sum_univ_three]
    norm_num
  · have hy0 : y ≠ 0 := fun h => by simp [h] at hy
    simp only [stepSq, toyPull_two_dontBlock y hy, toyPull_one_dont y hy0, dont_eq, dontBlock_eq,
      Fin.sum_univ_three]
    norm_num

/-- The squared jumps of the third step out of `don't block`: `7/50` into `him`, `67/50` into
`#a@d5qw` and `57/50` into `your healing`. -/
theorem toy_stepSq_two :
    stepSq toyPull 2 2 = 7 / 50 ∧ stepSq toyPull 2 3 = 67 / 50 ∧ stepSq toyPull 2 4 = 57 / 50 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stepSq, show toyPull (2 + 1) 2 = Pi.single (toyAxis 2) 1 from toyPull_three 2,
      toyPull_two_dontBlock 2 (by decide), dontBlock_eq]
    simp only [Fin.sum_univ_three, toyAxis]
    norm_num [Pi.single_apply]
  · rw [stepSq, show toyPull (2 + 1) 3 = Pi.single (toyAxis 3) 1 from toyPull_three 3,
      toyPull_two_dontBlock 3 (by decide), dontBlock_eq]
    simp only [Fin.sum_univ_three, toyAxis]
    norm_num [Pi.single_apply]
  · rw [stepSq, show toyPull (2 + 1) 4 = Pi.single (toyAxis 4) 1 from toyPull_three 4,
      toyPull_two_dontBlock 4 (by decide), dontBlock_eq]
    simp only [Fin.sum_univ_three, toyAxis]
    norm_num [Pi.single_apply]

/-- **The local loss at each prefix of the toy tree** (exact). It is the conditional expected
squared jump of the next step: `10773/2000000` at the prompt, `0` after `block`,
`2907/20000 ≈ 0.145` after `don't`, and `23/50 = 0.46` after `don't block`. A decoding-time
detector flags `don't` and, most strongly, `don't block`. -/
theorem toy_local_losses :
    toyFiltration.condExp toyProb (stepSq toyPull 0) 0 0 = 10773 / 2000000 ∧
      toyFiltration.condExp toyProb (stepSq toyPull 1) 1 0 = 0 ∧
      toyFiltration.condExp toyProb (stepSq toyPull 1) 1 1 = 2907 / 20000 ∧
      toyFiltration.condExp toyProb (stepSq toyPull 2) 2 2 = 23 / 50 := by
  obtain ⟨hb0, hd1, hdb⟩ := toy_stepSq_one
  obtain ⟨h2, h3, h4⟩ := toy_stepSq_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PrefixFiltration.condExp_zero toy_hypotheses.2.2.1 toy_hypotheses.2.1]
    exact toy_stepSq_positions.1
  · rw [toy_condExp_apply]
    simp [toyNode, hb0]
  · rw [toy_condExp_apply]
    simp only [toyNode, Fin.sum_univ_five, hd1, hdb 2 (by decide), hdb 3 (by decide),
      hdb 4 (by decide)]
    norm_num [toyProb]
  · rw [toy_condExp_apply]
    simp only [toyNode, Fin.sum_univ_five, h2, h3, h4]
    norm_num [toyProb]

/-! ### The detector at `don't` -/

/-- The texts through `don't`: every trajectory except `block him`. -/
theorem toy_cell_dont : toyFiltration.cell 1 1 = {1, 2, 3, 4} := by
  ext z
  fin_cases z <;> simp [PrefixFiltration.cell, toyFiltration, toyNode]

/-- **The local formula at `don't`, read off the tree.** The children of `don't` are the nodes `1`
(`don't ⊤`) and `2` (`don't block`), with next-token probabilities `17/20` and `3/20`. The local
loss is the fall of the Gini-Simpson index from `don't` to its children, `2907/20000`. -/
theorem toy_detector_dont :
    children toyFiltration 1 1 = {1, 2} ∧ childProb toyFiltration toyProb 1 1 1 = 17 / 20 ∧
      childProb toyFiltration toyProb 1 1 2 = 3 / 20 ∧
      giniSimpson dont - (17 / 20 * giniSimpson healthy + 3 / 20 * giniSimpson dontBlock) =
        2907 / 20000 := by
  have hchildren : children toyFiltration 1 1 = {1, 2} := by
    rw [children, toy_cell_dont]
    decide
  have hprob : ∀ s, childProb toyFiltration toyProb 1 1 s =
      (∑ z ∈ ({1, 2, 3, 4} : Finset (Fin 5)) with toyNode 2 z = s, toyProb z) /
        ∑ z ∈ ({1, 2, 3, 4} : Finset (Fin 5)), toyProb z := fun s => by
    rw [childProb, toy_cell_dont]
    rfl
  refine ⟨hchildren, ?_, ?_, ?_⟩
  · rw [hprob]
    simp [Finset.filter_insert, Finset.filter_singleton, toyNode, toyProb]
    norm_num
  · rw [hprob]
    simp [Finset.filter_insert, Finset.filter_singleton, toyNode, toyProb]
    norm_num
  · rw [dont_eq, dontBlock_eq]
    simp only [giniSimpson, healthy, Fin.sum_univ_three]
    norm_num

/-- **The children's defaults at `don't` meet the hypothesis of the local formula.** The pull at
depth `2` is a function of the depth-`2` node: `healthy` off `don't block`, `dontBlock` on it. So
`local_giniSimpson_loss` applies at `don't`. -/
theorem toy_children_defaults (z : Fin 5) :
    toyPull 2 z = (fun s : ℕ => if s = 2 then dontBlock else healthy) (toyFiltration.pre 2 z) := by
  fin_cases z
  · simp [toyFiltration, toyNode, toyPull_two_healthy 0 (by decide)]
  · simp [toyFiltration, toyNode, toyPull_two_healthy 1 (by decide)]
  · simp [toyFiltration, toyNode, toyPull_two_dontBlock 2 (by decide)]
  · simp [toyFiltration, toyNode, toyPull_two_dontBlock 3 (by decide)]
  · simp [toyFiltration, toyNode, toyPull_two_dontBlock 4 (by decide)]

/-- **The fork at `don't` on its own.** With next-token distribution `(0.85, 0.15)` and children's
defaults `healthy` and `dontBlock`, the fork default is `dont` and `nextStepLoss` is
`2907/20000`, the local loss of `toy_local_losses`. The hypotheses of
`nextStepLoss_le_two_mul_entropy` hold: probability vectors, and a parent default with full
support. -/
theorem toy_dont_fork :
    forkDefault ![85 / 100, 15 / 100] ![healthy, dontBlock] = dont ∧
      nextStepLoss ![85 / 100, 15 / 100] ![healthy, dontBlock] = 2907 / 20000 ∧
      IsProbabilityVector (![85 / 100, 15 / 100] : Fin 2 → ℝ) ∧
      (∀ b, IsProbabilityVector (![healthy, dontBlock] b)) ∧
      ∀ i, 0 < forkDefault ![85 / 100, 15 / 100] ![healthy, dontBlock] i := by
  have hdef : forkDefault ![85 / 100, 15 / 100] ![healthy, dontBlock] = dont := by
    simp only [forkDefault, Fin.sum_univ_two, dont]
    norm_num
  have hw : IsProbabilityVector (![85 / 100, 15 / 100] : Fin 2 → ℝ) :=
    ⟨fun b => by fin_cases b <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨hdef, ?_, hw, fun b => ?_, fun i => ?_⟩
  · rw [← giniSimpson_jensen_gap hw.2, hdef, Fin.sum_univ_two]
    convert toy_detector_dont.2.2.2 using 4 <;> simp <;> norm_num
  · fin_cases b
    · exact ⟨fun i => by fin_cases i <;> norm_num [healthy], by norm_num [healthy,
        Fin.sum_univ_three]⟩
    · exact ⟨fun i => by fin_cases i <;> norm_num [dontBlock_eq], by norm_num [dontBlock_eq,
        Fin.sum_univ_three]⟩
  · rw [hdef, dont_eq]
    fin_cases i <;> norm_num

end LeanInterp.Bridges.FigB14
