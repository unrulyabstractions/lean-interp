import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin

/-!
# The score-function identity (REINFORCE)

A policy `π_θ` over finitely many responses depends on a parameter `θ`. We want the derivative
of the expected reward `J(θ) = ∑_y π_θ(y) r(y)`. The reward `r` is a black box, so we cannot
differentiate through it. The **score-function identity** (also called the log-derivative trick
or REINFORCE) rewrites the gradient as an expectation we can sample:

  `∇J = ∑_y π_θ(y) r(y) ∇ln π_θ(y) = E_{y ∼ π_θ}[ r(y) ∇ln π_θ(y) ]`.

The vector `∇ln π_θ(y)` is the **score** of `y`. Because `∑_y π_θ(y) = 1` for every `θ`, the
scores average to zero, `E[∇ln π_θ] = 0`. Hence subtracting any constant baseline `b` from the
reward leaves the gradient unchanged: `E[(r - b) ∇ln π_θ] = ∇J`.

We state this for a one-parameter family `t ↦ π_t`, which covers every direction of a
multi-parameter policy (take `π_t = π_{θ + t v}`; see `RLForLLM.Softmax`).

Main declarations:

* `scoreFn`: `π'(y) / π(y)`, the derivative of `ln π_t(y)`.
* `hasDerivAt_log_policy`: the score is the derivative of `ln π_t(y)`.
* `sum_policy_deriv_eq_zero`, `expectation_score_eq_zero`: `E[score] = 0`.
* `hasDerivAt_expectedReward`: **`J'(t) = E[r · score]`**.
* `expectation_baseline_score`: **any constant baseline is unbiased**.
* `scoreFunction_sanity`: a two-response family where all hypotheses hold and `J' ≠ 0`.
-/

open Finset

namespace LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **The score** of response `y`: the derivative `π'(y) / π(y)` of `ln π_t(y)`, given the
policy value `p y` and its derivative `dp y`. -/
noncomputable def scoreFn (p dp : Y → ℝ) (y : Y) : ℝ := dp y / p y

section Family

variable {p : ℝ → Y → ℝ} {dp : ℝ → Y → ℝ}

omit [Fintype Y] in
/-- The score is the derivative of the log-probability: `d/dt ln π_t(y) = π'_t(y) / π_t(y)`. -/
theorem hasDerivAt_log_policy {t : ℝ} {y : Y} (hd : HasDerivAt (fun s => p s y) (dp t y) t)
    (hpos : 0 < p t y) :
    HasDerivAt (fun s => Real.log (p s y)) (scoreFn (p t) (dp t) y) t :=
  hd.log hpos.ne'

/-- **The total change of a distribution is zero.** If `∑_y π_t(y) = 1` for all `t`, the
derivatives `∑_y π'_t(y)` add up to zero. -/
theorem sum_policy_deriv_eq_zero (hd : ∀ y, HasDerivAt (fun s => p s y) (dp t y) t)
    (hsum : ∀ s, ∑ y, p s y = 1) : ∑ y, dp t y = 0 := by
  have sum_deriv : HasDerivAt (fun s => ∑ y, p s y) (∑ y, dp t y) t :=
    HasDerivAt.fun_sum fun y _ => hd y
  have const : (fun s => ∑ y, p s y) = fun _ => (1 : ℝ) := funext hsum
  rw [const] at sum_deriv
  exact sum_deriv.unique (hasDerivAt_const t (1 : ℝ))

/-- **The score has mean zero**: `E_{y ∼ π_t}[score(y)] = 0`. -/
theorem expectation_score_eq_zero (hd : ∀ y, HasDerivAt (fun s => p s y) (dp t y) t)
    (hpos : ∀ y, 0 < p t y) (hsum : ∀ s, ∑ y, p s y = 1) :
    ∑ y, p t y * scoreFn (p t) (dp t) y = 0 := by
  have each : ∀ y, p t y * scoreFn (p t) (dp t) y = dp t y := fun y => by
    unfold scoreFn
    field_simp [(hpos y).ne']
  simp only [each]
  exact sum_policy_deriv_eq_zero hd hsum

/-- **The score-function identity.** The derivative of the expected reward
`J(t) = ∑_y π_t(y) r(y)` is `E_{y ∼ π_t}[r(y) · score(y)]`. -/
theorem hasDerivAt_expectedReward (r : Y → ℝ)
    (hd : ∀ y, HasDerivAt (fun s => p s y) (dp t y) t) (hpos : ∀ y, 0 < p t y) :
    HasDerivAt (fun s => ∑ y, p s y * r y)
      (∑ y, p t y * (r y * scoreFn (p t) (dp t) y)) t := by
  have each : ∀ y, p t y * (r y * scoreFn (p t) (dp t) y) = dp t y * r y := fun y => by
    unfold scoreFn
    field_simp [(hpos y).ne']
  simp only [each]
  exact HasDerivAt.fun_sum fun y _ => (hd y).mul_const (r y)

/-- **Any constant baseline is unbiased.** Subtracting a number `b` that does not depend on the
response from the reward changes nothing in expectation:
`E[(r - b) · score] = E[r · score]`. -/
theorem expectation_baseline_score (r : Y → ℝ) (b : ℝ)
    (hd : ∀ y, HasDerivAt (fun s => p s y) (dp t y) t) (hpos : ∀ y, 0 < p t y)
    (hsum : ∀ s, ∑ y, p s y = 1) :
    ∑ y, p t y * ((r y - b) * scoreFn (p t) (dp t) y)
      = ∑ y, p t y * (r y * scoreFn (p t) (dp t) y) := by
  have zero := expectation_score_eq_zero hd hpos hsum
  have split : ∀ y, p t y * ((r y - b) * scoreFn (p t) (dp t) y)
      = p t y * (r y * scoreFn (p t) (dp t) y) - b * (p t y * scoreFn (p t) (dp t) y) :=
    fun y => by ring
  simp only [split, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]

/-- **The baselined estimator is the gradient.** The derivative of the expected reward equals
`E[(r - b) · score]` for every constant baseline `b`. -/
theorem hasDerivAt_expectedReward_baseline (r : Y → ℝ) (b : ℝ)
    (hd : ∀ y, HasDerivAt (fun s => p s y) (dp t y) t) (hpos : ∀ y, 0 < p t y)
    (hsum : ∀ s, ∑ y, p s y = 1) :
    HasDerivAt (fun s => ∑ y, p s y * r y)
      (∑ y, p t y * ((r y - b) * scoreFn (p t) (dp t) y)) t := by
  rw [expectation_baseline_score r b hd hpos hsum]
  exact hasDerivAt_expectedReward r hd hpos

end Family

/-! ### Sanity instance -/

/-- **Sanity check.** Two responses with probabilities `(1/2 + t/4, 1/2 - t/4)`: all hypotheses
of the score-function identity hold, the derivative of the expected reward for rewards `(1, 0)`
is `1/4`, and it equals the sampled form `E[r · score]`. -/
theorem scoreFunction_sanity :
    let p : ℝ → Fin 2 → ℝ := fun t y => if y = 0 then 1 / 2 + t / 4 else 1 / 2 - t / 4
    let r : Fin 2 → ℝ := ![1, 0]
    (∀ s, ∑ y, p s y = 1) ∧
    HasDerivAt (fun s => ∑ y, p s y * r y) (1 / 4) 0 ∧
    ∑ y, p 0 y * (r y * scoreFn (p 0) (fun y => if y = 0 then 1 / 4 else -(1 / 4)) y) = 1 / 4 ∧
    ∑ y, p 0 y * scoreFn (p 0) (fun y => if y = 0 then 1 / 4 else -(1 / 4)) y = 0 := by
  intro p r
  have hd : ∀ y, HasDerivAt (fun s => p s y) (if y = 0 then 1 / 4 else -(1 / 4)) 0 := fun y => by
    fin_cases y
    · convert ((hasDerivAt_id (0 : ℝ)).div_const 4).const_add (1 / 2) using 1 <;> simp [p]
    · convert ((hasDerivAt_id (0 : ℝ)).div_const 4).const_sub (1 / 2) using 1 <;> simp [p]
  have hpos : ∀ y, 0 < p 0 y := fun y => by fin_cases y <;> simp [p]
  have := hasDerivAt_expectedReward (p := p) (dp := fun _ y => if y = 0 then 1 / 4 else -(1 / 4))
    (t := 0) r hd hpos
  have hsum : ∀ s, ∑ y, p s y = 1 := fun s => by
    simp [p, Fin.sum_univ_two]
    norm_num
  refine ⟨hsum, ?_, ?_, ?_⟩
  · convert this using 1
    simp [scoreFn, p, r, Fin.sum_univ_two]
    norm_num
  · simp [scoreFn, p, r, Fin.sum_univ_two]
    norm_num
  · exact expectation_score_eq_zero (p := p) (dp := fun _ y => if y = 0 then 1 / 4 else -(1 / 4))
      (t := 0) hd hpos hsum

end LeanInterp.RLForLLM
