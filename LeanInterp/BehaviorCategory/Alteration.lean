import LeanInterp.BehaviorCategory.Basic
import LeanInterp.BehaviorDynamics.Pinsker
import LeanInterp.DifferentialTreatment.Behavior

/-!
# Interpretability as bounds on alteration, once for every characterization

Suppose the distribution of responses changes from `p` to `q`. Here `p` and `q` are probability
vectors, real vectors with nonnegative entries that sum to `1`. They can be a base model and an
altered one, two groups of users, or a model and the image of its abstraction. The **total
variation** `TV(q, p)` is the largest gap between the probabilities that `p` and `q` give to one
set of responses.

* **The axis-shift bound.** For every behavior characterization `B : Y → [0, 1]^n`, the average
  score on any axis moves by at most `TV(q, p)` (`axisShift_le_tv_le_sqrt_kl`).
* **Pinsker's inequality.** `TV(q, p) ≤ √(KL(q ‖ p) / 2)`. It needs `p > 0`, since otherwise the
  KL divergence can be infinite.
* **Instances.** Four alteration bounds of the library are this bound for a suitable
  characterization and pair of distributions (`Instances.lean`).

Re-encoding the axes moves the bound along. A morphism `f : B ⟶ B'` is `L`-**Lipschitz** in the
sup distance when it stretches the largest coordinate gap by at most a factor `L`. Then every axis
of `B'` moves by at most `L · TV(q, p)` (`axisShift_map_le`). The target of a morphism is itself
a characterization, so the axis-shift bound also applies to it. The Lipschitz form is sharper
when `L < 1`: halving every axis halves the bound (`halve_shift_nondegenerate`).

The axis mean `∑ p(y) B(y)ᵢ` is `DifferentialTreatment.axisMean`. Lean's type of distributions is
`PMF`, and for a `PMF` the axis mean is Homogenization's default behavior
(`DifferentialTreatment.defaultBehavior_eq_axisMean`). This file uses probability vectors because
the total variation and KL lemmas of the library use them.

## Main declarations

* `axisShift_le_tv_le_sqrt_kl`: shift `≤ TV ≤ √(KL/2)`, the axis-shift bound.
* `axisMean_map`: axis means move along morphisms, the naturality of the default behavior.
* `axisShift_map_le`, `axisShift_map_le_sqrt_kl`: the bound pushed forward, scaled by `L`.
* `axisShift_attained`, `halve_shift_nondegenerate`: the bounds are attained.
-/

namespace LeanInterp.BehaviorCategory

open CategoryTheory Finset LeanInterp.Homogenization
open LeanInterp.DifferentialTreatment (axisMean)

universe u

variable {Y : Type u} [Fintype Y] {n : ℕ}

/-! ### The axis-shift bound -/

/-- **Pinsker's inequality, solved for `TV`**: `TV(q, p) ≤ √(KL(q ‖ p) / 2)` for probability
vectors with `p` positive (`pinsker_finite`). -/
theorem tv_le_sqrt_kl {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hpos : ∀ y, 0 < p y) : totalVariationDist q p ≤ √(klDiv q p / 2) := by
  have pinsker := pinsker_finite hp hq hpos
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- **Interpretability bounds alteration.** For every characterization `B` with values in
`[0, 1]`, every two probability vectors `p` and `q` on responses and every axis `i`, the axis
mean moves by at most `TV(q, p)`. When `p` is positive, `TV(q, p) ≤ √(KL(q ‖ p) / 2)`. -/
theorem axisShift_le_tv_le_sqrt_kl (B : BehaviorCharacterization Y n) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (i : Fin n) :
    |axisMean B q i - axisMean B p i| ≤ totalVariationDist q p ∧
      ((∀ y, 0 < p y) → totalVariationDist q p ≤ √(klDiv q p / 2)) := by
  refine ⟨abs_expect_sub_le_tv hp hq (fun y => (B.score_mem y i).1)
    (fun y => (B.score_mem y i).2), tv_le_sqrt_kl hp hq⟩

/-- The axis-shift bound, chained: every axis moves by at most `√(KL(q ‖ p) / 2)`. -/
theorem axisShift_le_sqrt_kl (B : BehaviorCharacterization Y n) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y)
    (i : Fin n) : |axisMean B q i - axisMean B p i| ≤ √(klDiv q p / 2) :=
  let h := axisShift_le_tv_le_sqrt_kl B hp hq i
  h.1.trans (h.2 hpos)

/-- **The whole vector of axis means moves by at most `TV`**, in the sup distance on `ℝ^n`. -/
theorem dist_axisMean_le_tv (B : BehaviorCharacterization Y n) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    dist (axisMean B q) (axisMean B p) ≤ totalVariationDist q p :=
  (dist_pi_le_iff (totalVariationDist_nonneg q p)).2 fun i => by
    rw [Real.dist_eq]
    exact (axisShift_le_tv_le_sqrt_kl B hp hq i).1

/-! ### Pushing the bound forward along a morphism -/

/-- The axis mean under a probability vector is the default behavior of the matching `PMF`. -/
theorem axisMean_eq_defaultBehavior (B : BehaviorCharacterization Y n) {p : Y → ℝ}
    (hp : IsProbabilityVector p) : axisMean B p = defaultBehavior hp.toPMF B := by
  funext i
  rw [DifferentialTreatment.defaultBehavior_eq_axisMean]
  simp only [hp.toPMF_toReal]

/-- **Axis means move along morphisms.** For a morphism `f : B ⟶ B'` and a probability vector
`p`, the axis means of `B'` are `f` applied to the axis means of `B`. This is
`defaultBehavior_map` for probability vectors. -/
theorem axisMean_map {X X' : CharCat Y} (f : X ⟶ X') {p : Y → ℝ}
    (hp : IsProbabilityVector p) : axisMean X'.char p = f.map (axisMean X.char p) := by
  rw [axisMean_eq_defaultBehavior _ hp, axisMean_eq_defaultBehavior _ hp, defaultBehavior_map]

/-- **The bound pushed forward along a morphism.** If the affine map of `f : B ⟶ B'` is
`L`-Lipschitz for the sup distance, every axis of `B'` moves by at most `L · TV(q, p)`. -/
theorem axisShift_map_le {X X' : CharCat Y} (f : X ⟶ X') {L : NNReal}
    (hL : LipschitzWith L f.map) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (j : Fin X'.n) :
    |axisMean X'.char q j - axisMean X'.char p j| ≤ L * totalVariationDist q p := by
  rw [axisMean_map f hp, axisMean_map f hq, ← Real.dist_eq]
  calc dist (f.map (axisMean X.char q) j) (f.map (axisMean X.char p) j)
      ≤ dist (f.map (axisMean X.char q)) (f.map (axisMean X.char p)) := dist_le_pi_dist _ _ j
    _ ≤ L * dist (axisMean X.char q) (axisMean X.char p) := hL.dist_le_mul _ _
    _ ≤ L * totalVariationDist q p :=
        mul_le_mul_of_nonneg_left (dist_axisMean_le_tv X.char hp hq) L.coe_nonneg

/-- **The KL form, pushed forward**: every axis of `B'` moves by at most `L · √(KL(q ‖ p) / 2)`
when `p` is positive. -/
theorem axisShift_map_le_sqrt_kl {X X' : CharCat Y} (f : X ⟶ X') {L : NNReal}
    (hL : LipschitzWith L f.map) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (j : Fin X'.n) :
    |axisMean X'.char q j - axisMean X'.char p j| ≤ L * √(klDiv q p / 2) := by
  exact (axisShift_map_le f hL hp hq j).trans
    (mul_le_mul_of_nonneg_left (tv_le_sqrt_kl hp hq hpos) L.coe_nonneg)

/-! ### Sanity checks: the bounds are attained -/

/-- **Halving is `1/2`-Lipschitz** in the sup distance. -/
theorem lipschitz_halve {m : ℕ} {Z : Type u} (B : BehaviorCharacterization Z m) :
    LipschitzWith (1 / 2) (halve B).map :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [halve_map_apply, halve_map_apply, dist_smul₀]
    norm_num

/-- The two-response characterization that scores response `i` by `i`. -/
noncomputable def coinAxis : BehaviorCharacterization (Fin 2) 1 where
  score y _ := ![0, 1] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- The uniform distribution `(1/2, 1/2)` on two responses, positive and a probability vector. -/
theorem uniform_two : IsProbabilityVector (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
    ∀ y, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) y :=
  ⟨⟨fun y => by fin_cases y <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    fun y => by fin_cases y <;> norm_num⟩

/-- The distribution `(1/4, 3/4)` on two responses is a probability vector. -/
theorem tilted_two : IsProbabilityVector (![1 / 4, 3 / 4] : Fin 2 → ℝ) :=
  ⟨fun y => by fin_cases y <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- `TV((1/4, 3/4), (1/2, 1/2)) = 1/4`. -/
theorem tv_tilted_uniform :
    totalVariationDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 1 / 4 := by
  simp only [totalVariationDist, Fin.sum_univ_two]
  norm_num [abs_of_neg, abs_of_pos]

/-- **The axis-shift bound is attained** in a non-degenerate case. Base distribution
`(1/2, 1/2)`, altered distribution `(1/4, 3/4)`, the axis `coinAxis`. The hypotheses hold, the
total variation is positive, and the axis mean moves by exactly `TV = 1/4`. -/
theorem axisShift_attained :
    IsProbabilityVector (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      IsProbabilityVector (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∧
      (∀ y, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) y) ∧
      0 < totalVariationDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ∧
      |axisMean coinAxis ![1 / 4, 3 / 4] 0 - axisMean coinAxis ![1 / 2, 1 / 2] 0| =
        totalVariationDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![1 / 2, 1 / 2] := by
  refine ⟨uniform_two.1, tilted_two, uniform_two.2, by rw [tv_tilted_uniform]; norm_num, ?_⟩
  rw [tv_tilted_uniform]
  simp only [axisMean, coinAxis, Fin.sum_univ_two]
  norm_num

/-- **The pushed-forward bound is sharper and attained.** After halving `coinAxis`, the axis
mean moves by `1/8 = (1/2) · TV`, which the Lipschitz bound `axisShift_map_le` gives exactly. The
direct bound `TV = 1/4` is loose by a factor `2`. -/
theorem halve_shift_nondegenerate :
    |axisMean (halveChar coinAxis) ![1 / 4, 3 / 4] 0 -
        axisMean (halveChar coinAxis) ![1 / 2, 1 / 2] 0| = 1 / 8 ∧
      ((1 / 2 : NNReal) : ℝ) *
        totalVariationDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 1 / 8 := by
  rw [tv_tilted_uniform]
  simp only [axisMean, halveChar, coinAxis, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  norm_num

end LeanInterp.BehaviorCategory
