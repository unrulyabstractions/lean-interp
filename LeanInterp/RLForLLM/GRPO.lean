import LeanInterp.RLForLLM.GroupSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Baselines in policy-gradient estimators, and GRPO

REINFORCE estimates the policy gradient `g = ∑_y π(y) r(y) s(y)` from samples, where `s` is the
score of the policy in some direction (see `RLForLLM.ScoreFunction`). We only use two facts
about `s`: it is a function on responses, and `E_π[s] = ∑_y π(y) s(y) = 0`.

**GRPO** (Shao et al., DeepSeekMath 2024) draws a group of `G` responses, scores each with the
reward `Rᵢ = r(yᵢ)`, and replaces `Rᵢ` by an **advantage** `Aᵢ` that subtracts a baseline
computed from the group. The gradient estimate for the group is `(1/G) ∑ᵢ Aᵢ s(yᵢ)`.

We compare three baselines.

* **Constant baseline** `b`: `Aᵢ = Rᵢ - b`. Unbiased, since `E[s] = 0`.
* **Leave-one-out (LOO) baseline**: `Aᵢ = Rᵢ - mean of the other G - 1 rewards`. The baseline
  does not depend on `yᵢ`, so the estimate is unbiased.
* **Group-mean baseline** (GRPO): `Aᵢ = Rᵢ - mean of all G rewards`. The baseline contains `Rᵢ`
  itself. We prove `Aᵢ = ((G - 1) / G) · LOO advantage`, so the estimate has expectation exactly
  `((G - 1) / G) g`. It is biased by the factor `(G - 1) / G`, which shrinks the gradient but does
  not change its direction.

Dividing by the group's standard deviation is treated in `RLForLLM.GRPOStd`.

Main declarations:

* `looAdvantage`, `meanAdvantage`, `meanAdvantage_eq_scaled_loo`.
* `gradientEstimator`, `policyGradient`.
* `constantBaseline_unbiased`, `loo_unbiased`, `groupMean_expectation`.
* `grpo_sanity`: a two-response example where the group-mean estimate is strictly biased.
-/

open Finset

namespace LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {G : ℕ}

/-- **The policy gradient** `g = ∑_y π(y) r(y) s(y)` for a score `s`. -/
def policyGradient (π r s : Y → ℝ) : ℝ := ∑ y, π y * (r y * s y)

/-- **The leave-one-out baseline** of sample `i`: the mean of the other `G - 1` rewards. -/
noncomputable def looBaseline (R : Fin G → ℝ) (i : Fin G) : ℝ :=
  (∑ j ∈ univ.erase i, R j) / ((G : ℝ) - 1)

/-- **The leave-one-out advantage** `Rᵢ - mean of the other rewards`. -/
noncomputable def looAdvantage (R : Fin G → ℝ) (i : Fin G) : ℝ := R i - looBaseline R i

/-- **The group-mean advantage** `Rᵢ - mean of all rewards`, as used by GRPO. -/
noncomputable def meanAdvantage (R : Fin G → ℝ) (i : Fin G) : ℝ := R i - (∑ j, R j) / G

/-- **The gradient estimator** of a group `ys`, for a rule `A` that turns the group's rewards
into advantages: `(1/G) ∑ᵢ Aᵢ s(yᵢ)`. -/
noncomputable def gradientEstimator (A : (Fin G → ℝ) → Fin G → ℝ) (r s : Y → ℝ)
    (ys : Fin G → Y) : ℝ :=
  (1 / (G : ℝ)) * ∑ i, A (fun j => r (ys j)) i * s (ys i)

/-- **The group-mean advantage is a rescaled LOO advantage.** For `G ≥ 2`,
`Rᵢ - mean(R) = ((G - 1) / G) (Rᵢ - mean of the others)`. -/
theorem meanAdvantage_eq_scaled_loo (hG : 2 ≤ G) (R : Fin G → ℝ) (i : Fin G) :
    meanAdvantage R i = (((G : ℝ) - 1) / G) * looAdvantage R i := by
  have hG' : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hne : (G : ℝ) - 1 ≠ 0 := by linarith
  have hG0 : (G : ℝ) ≠ 0 := by linarith
  have erase : ∑ j ∈ univ.erase i, R j = (∑ j, R j) - R i := by
    rw [← sum_erase_add univ R (mem_univ i)]
    ring
  unfold meanAdvantage looAdvantage looBaseline
  rw [erase]
  field_simp
  ring

/-- **Constant baselines give an unbiased estimate.** For every number `b`, the estimator with
`Aᵢ = Rᵢ - b` has expectation `g`. -/
theorem constantBaseline_unbiased {π r s : Y → ℝ} (hπ : ∑ y, π y = 1) (hs : ∑ y, π y * s y = 0)
    (hG : 0 < G) (b : ℝ) :
    groupExpectation π (gradientEstimator (fun R i => R i - b) r s : (Fin G → Y) → ℝ)
      = policyGradient π r s := by
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne'
  have per_coordinate : ∀ i : Fin G, groupExpectation π
      (fun ys : Fin G → Y => (r (ys i) - b) * s (ys i)) = policyGradient π r s := fun i => by
    rw [groupExpectation_coord hπ i (fun y => (r y - b) * s y)]
    have : ∀ y, π y * ((r y - b) * s y) = π y * (r y * s y) - b * (π y * s y) := fun y => by ring
    simp only [this, sum_sub_distrib, ← mul_sum, hs, mul_zero, sub_zero, policyGradient]
  unfold gradientEstimator
  rw [groupExpectation_const_mul, groupExpectation_sum]
  simp only [per_coordinate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The leave-one-out estimate is unbiased.** For a group of `G ≥ 2` independent samples, the
estimator with the LOO advantage has expectation exactly the policy gradient `g`. The baseline
for sample `i` uses only the other samples, which are independent of `yᵢ`, so it contributes
`E[s] · E[r] = 0`. -/
theorem loo_unbiased {π r s : Y → ℝ} (hπ : ∑ y, π y = 1) (hs : ∑ y, π y * s y = 0)
    (hG : 2 ≤ G) :
    groupExpectation π (gradientEstimator looAdvantage r s : (Fin G → Y) → ℝ)
      = policyGradient π r s := by
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have per_coordinate : ∀ i : Fin G, groupExpectation π
      (fun ys : Fin G → Y => looAdvantage (fun j => r (ys j)) i * s (ys i))
        = policyGradient π r s := fun i => by
    have pointwise : ∀ ys : Fin G → Y, looAdvantage (fun j => r (ys j)) i * s (ys i)
        = r (ys i) * s (ys i)
          + (-(1 / ((G : ℝ) - 1))) * ∑ j ∈ univ.erase i, s (ys i) * r (ys j) := fun ys => by
      unfold looAdvantage looBaseline
      rw [← mul_sum]
      ring
    have cross : ∀ j ∈ univ.erase i, groupExpectation π
        (fun ys : Fin G → Y => s (ys i) * r (ys j)) = 0 := fun j hj => by
      rw [groupExpectation_pair hπ (Finset.ne_of_mem_erase hj).symm s r, hs, zero_mul]
    simp only [pointwise]
    rw [groupExpectation_add, groupExpectation_const_mul, groupExpectation_sum,
      sum_eq_zero cross, mul_zero, add_zero,
      groupExpectation_coord hπ i (fun y => r y * s y)]
    rfl
  unfold gradientEstimator
  rw [groupExpectation_const_mul, groupExpectation_sum]
  simp only [per_coordinate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The group-mean estimate is biased by exactly `(G - 1) / G`.** GRPO subtracts the mean of
all `G` rewards, including `Rᵢ` itself. The estimate has expectation `((G - 1) / G) g`, so it
points in the right direction but is too short by `g / G`. -/
theorem groupMean_expectation {π r s : Y → ℝ} (hπ : ∑ y, π y = 1) (hs : ∑ y, π y * s y = 0)
    (hG : 2 ≤ G) :
    groupExpectation π (gradientEstimator meanAdvantage r s : (Fin G → Y) → ℝ)
      = (((G : ℝ) - 1) / G) * policyGradient π r s := by
  have scaled : ∀ ys : Fin G → Y, gradientEstimator meanAdvantage r s ys
      = (((G : ℝ) - 1) / G) * gradientEstimator looAdvantage r s ys := fun ys => by
    unfold gradientEstimator
    simp only [meanAdvantage_eq_scaled_loo hG, mul_assoc, ← mul_sum]
    ring
  have as_function : (gradientEstimator meanAdvantage r s : (Fin G → Y) → ℝ)
      = fun ys => (((G : ℝ) - 1) / G) * gradientEstimator looAdvantage r s ys := funext scaled
  rw [as_function, groupExpectation_const_mul, loo_unbiased hπ hs hG]

/-- **The group-mean estimate is unbiased only when the gradient is zero** (for `G ≥ 2`). The
bias `-g / G` vanishes exactly when `g = 0`. -/
theorem groupMean_unbiased_iff {π r s : Y → ℝ} (hπ : ∑ y, π y = 1) (hs : ∑ y, π y * s y = 0)
    (hG : 2 ≤ G) :
    groupExpectation π (gradientEstimator meanAdvantage r s : (Fin G → Y) → ℝ)
        = policyGradient π r s ↔ policyGradient π r s = 0 := by
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [groupMean_expectation hπ hs hG]
  constructor
  · intro h
    have gap : policyGradient π r s / G = 0 := by
      calc policyGradient π r s / G
          = policyGradient π r s - (((G : ℝ) - 1) / G) * policyGradient π r s := by
            field_simp
            ring
        _ = 0 := by rw [h, sub_self]
    exact (div_eq_zero_iff.1 gap).resolve_right hG0
  · intro h
    rw [h, mul_zero]

/-! ### Sanity instance -/

/-- **Sanity check.** Two equally likely responses, rewards `(1, 0)`, scores `(1/2, -1/2)`, and
groups of size `2`. The hypotheses hold, the gradient is `1/4`, the LOO estimate has expectation
`1/4`, and the group-mean estimate has expectation `1/8`: strictly biased. -/
theorem grpo_sanity :
    let π : Fin 2 → ℝ := fun _ => 1 / 2
    let r : Fin 2 → ℝ := ![1, 0]
    let s : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
    (∑ y, π y = 1) ∧ (∑ y, π y * s y = 0) ∧ policyGradient π r s = 1 / 4 ∧
    groupExpectation π (gradientEstimator looAdvantage r s : (Fin 2 → Fin 2) → ℝ) = 1 / 4 ∧
    groupExpectation π (gradientEstimator meanAdvantage r s : (Fin 2 → Fin 2) → ℝ) = 1 / 8 := by
  intro π r s
  have hπ : ∑ y, π y = 1 := by simp [π]
  have hs : ∑ y, π y * s y = 0 := by simp [π, s, Fin.sum_univ_two]
  have hg : policyGradient π r s = 1 / 4 := by
    simp [policyGradient, π, r, s, Fin.sum_univ_two]
    norm_num
  refine ⟨hπ, hs, hg, ?_, ?_⟩
  · rw [loo_unbiased hπ hs le_rfl, hg]
  · rw [groupMean_expectation hπ hs le_rfl, hg]
    norm_num

end LeanInterp.RLForLLM
