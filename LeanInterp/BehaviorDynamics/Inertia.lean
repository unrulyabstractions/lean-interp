import LeanInterp.BehaviorDynamics.Pinsker
import LeanInterp.RLForLLM.Gibbs

/-!
# Inertia: a KL budget bounds how far a behavior can move

Theorem 3 of the behavior-dynamics program. A behavior `b : Y → [0,1]` has a mean under every
distribution on responses. If a fine-tuned model `q` stays close to the base model `p`, the
mean of `b` cannot move far.

* `abs_expect_sub_le_tv` (in `Pinsker.lean`): `|E_q[b] - E_p[b]| ≤ TV(q, p)`.
* `pinsker_finite` and `abs_expect_sub_le_sqrt` (in `Pinsker.lean`): if `KL(q ‖ p) ≤ ε` then
  `|E_q[b] - E_p[b]| ≤ √(ε / 2)`. Mathlib has no Pinsker inequality for finite distributions, so
  `Pinsker.lean` proves it.
* `behaviorShift_le_sqrt_budget`: the same bound with the budget `ε` as a hypothesis.
* `rlhf_klDiv_le`: for the KL-regularized RLHF optimum `π*` (the Gibbs policy of
  `RLForLLM.Gibbs`) with rewards in `[lo, hi]`, `KL(π* ‖ π_ref) ≤ (hi - lo) / β`.
* `rlhf_behaviorShift_le`: **inertia of the RLHF optimum.** For every behavior `b` in `[0,1]`,
  `|E_{π*}[b] - E_{π_ref}[b]| ≤ √((hi - lo) / (2 β))`.
* `rlhf_shift_nondegenerate`: a two-response example where the shift is nonzero.

The bound is a bound on the size of a shift. It does not say which behaviors move.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real LeanInterp LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **Inertia under a KL budget** (Theorem 3). If `KL(q ‖ p) ≤ ε`, every behavior `b` with values
in `[0, 1]` has `|E_q[b] - E_p[b]| ≤ √(ε / 2)`. -/
theorem behaviorShift_le_sqrt_budget {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) {ε : ℝ} (hkl : klDiv q p ≤ ε) :
    |∑ y, q y * b y - ∑ y, p y * b y| ≤ √(ε / 2) :=
  (abs_expect_sub_le_sqrt hp hq hpos hb0 hb1).trans
    (Real.sqrt_le_sqrt (by linarith))

section RLHF

variable {ref r : Y → ℝ} {β : ℝ}

/-- **The KL cost of the RLHF optimum is at most the reward range over `β`.** If every reward
lies in `[lo, hi]`, then `KL(π* ‖ π_ref) ≤ (hi - lo) / β`. The reference model itself is a
feasible policy with value `E_ref[r] ≥ lo`, so the optimum value `β ln Z` is at least `lo`,
while `E_{π*}[r] ≤ hi`. -/
theorem rlhf_klDiv_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y) (hβ : 0 < β)
    {lo hi : ℝ} (hlo : ∀ y, lo ≤ r y) (hhi : ∀ y, r y ≤ hi) :
    klDiv (gibbsPolicy ref r β) ref ≤ (hi - lo) / β := by
  have hstar := gibbsPolicy_isProbabilityVector r β href hpos
  have hopt := klRegularizedObjective_gibbsPolicy (r := r) href hpos hβ
  have hrefle := klRegularizedObjective_le (r := r) href hpos hβ href
  unfold klRegularizedObjective at hopt hrefle
  rw [klDiv_self, mul_zero, sub_zero] at hrefle
  have hlo' : lo ≤ ∑ y, ref y * r y := by
    calc lo = ∑ y, ref y * lo := by rw [← sum_mul, href.2, one_mul]
      _ ≤ ∑ y, ref y * r y := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo y) (href.1 y)
  have hhi' : ∑ y, gibbsPolicy ref r β y * r y ≤ hi := by
    calc ∑ y, gibbsPolicy ref r β y * r y ≤ ∑ y, gibbsPolicy ref r β y * hi :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hstar.1 y)
      _ = hi := by rw [← sum_mul, hstar.2, one_mul]
  rw [le_div_iff₀ hβ]
  nlinarith

/-- **Inertia of the RLHF optimum** (Theorem 3, applied to `RLForLLM.Gibbs`). The KL-regularized
RLHF optimum `π*` with temperature `β` and rewards in `[lo, hi]` moves the mean of every behavior
`b` with values in `[0, 1]` by at most `√((hi - lo) / (2 β))`. The behavior shift is bounded by
the KL budget `(hi - lo) / β`. -/
theorem rlhf_behaviorShift_le (href : IsProbabilityVector ref) (hpos : ∀ y, 0 < ref y)
    (hβ : 0 < β) {lo hi : ℝ} (hlo : ∀ y, lo ≤ r y) (hhi : ∀ y, r y ≤ hi) {b : Y → ℝ}
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, gibbsPolicy ref r β y * b y - ∑ y, ref y * b y| ≤ √((hi - lo) / β / 2) :=
  behaviorShift_le_sqrt_budget href (gibbsPolicy_isProbabilityVector r β href hpos) hpos hb0 hb1
    (rlhf_klDiv_le href hpos hβ hlo hhi)

end RLHF

/-- **The hypotheses are met, and the shift is real.** Two responses, a uniform reference, reward
`(0, 1)`, `β = 1`, and the behavior equal to the reward. The optimum moves the mean of `b` away
from `1/2`, and the shift obeys the bound with `lo = 0`, `hi = 1`. -/
theorem rlhf_shift_nondegenerate :
    ∃ (ref r b : Fin 2 → ℝ), IsProbabilityVector ref ∧ (∀ y, 0 < ref y) ∧
      (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧
      0 < |∑ y, gibbsPolicy ref r 1 y * b y - ∑ y, ref y * b y| ∧
      |∑ y, gibbsPolicy ref r 1 y * b y - ∑ y, ref y * b y| ≤ √((1 - 0) / 1 / 2) := by
  have href : IsProbabilityVector (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
    ⟨fun _ => by norm_num, by simp⟩
  have hpos : ∀ _y : Fin 2, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have hb : ∀ y : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) y ∧ (![0, 1] : Fin 2 → ℝ) y ≤ 1 :=
    fun y => by fin_cases y <;> norm_num
  refine ⟨_, ![0, 1], ![0, 1], href, hpos, hb, ?_, ?_⟩
  · have hz : 0 < partitionFunction (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] 1 :=
      partitionFunction_pos _ _ href hpos
    have hne : ∑ y, gibbsPolicy (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] 1 y * (![0, 1] :
        Fin 2 → ℝ) y ≠ ∑ y : Fin 2, (1 / 2 : ℝ) * (![0, 1] : Fin 2 → ℝ) y := by
      simp only [gibbsPolicy, Fin.sum_univ_two, partitionFunction] at hz ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, mul_zero, mul_one,
        zero_add, Real.exp_zero] at hz ⊢
      intro h
      have he : Real.exp 1 = 1 := by
        field_simp at h
        linarith
      exact absurd he (ne_of_gt (Real.one_lt_exp_iff.2 one_pos))
    exact abs_pos.2 (sub_ne_zero.2 hne)
  · exact rlhf_behaviorShift_le href hpos one_pos (lo := 0) (hi := 1)
      (fun y => by fin_cases y <;> norm_num) (fun y => by fin_cases y <;> norm_num)
      (fun y => (hb y).1) (fun y => (hb y).2)

end LeanInterp.BehaviorDynamics
