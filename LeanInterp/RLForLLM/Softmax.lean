import LeanInterp.RLForLLM.ScoreFunction
import LeanInterp.Common.Information

/-!
# The softmax policy and its policy gradient

A language model picks the next response from a **softmax** over logits `θ`:
`π_θ(y) = exp(θ(y)) / ∑_k exp(θ(k))`. This file applies the score-function identity of
`RLForLLM.ScoreFunction` to it, for a finite set `Y` of responses.

Moving the logits along a direction `v` changes the log-probability of `y` at the rate
`v(y) - ∑_k π_θ(k) v(k)`: how much `v` favors `y` minus how much it favors a typical response.
We call this the **softmax score** of `y` in direction `v`. It follows that

* the derivative of `J(θ) = ∑_y π_θ(y) r(y)` in direction `v` is `E[r · score_v]`;
* in the coordinate direction `e_k` it equals `π_θ(k) (r(k) - J(θ))`.

The second formula is the familiar softmax policy gradient: raise the logit of every response
whose reward beats the average, in proportion to its probability.

Main declarations:

* `softmaxPolicy`, `softmaxPolicy_isProbabilityVector`, `softmaxScore`.
* `hasDerivAt_softmaxPolicy`: the derivative of one probability along a line of logits.
* `hasDerivAt_softmaxReturn`: the derivative of the expected reward, as `E[r · score]`.
* `softmaxGradient_coord`: the coordinate formula `π(k) (r(k) - J)`.
* `softmaxScore_expectation`: the scores average to zero.
* `softmax_baseline`: any constant baseline leaves the gradient unchanged.
* `softmax_sanity`: a three-response example with a nonzero gradient.
-/

noncomputable section

open Finset

namespace LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **The softmax policy** `π_θ(y) = exp(θ y) / ∑_k exp(θ k)`. -/
def softmaxPolicy (θ : Y → ℝ) (y : Y) : ℝ := Real.exp (θ y) / ∑ k, Real.exp (θ k)

/-- **The softmax score** of `y` in direction `v`: `v(y) - ∑_k π_θ(k) v(k)`. It is the
derivative of `ln π_{θ + s v}(y)` in `s`. -/
def softmaxScore (θ v : Y → ℝ) (y : Y) : ℝ := v y - ∑ k, softmaxPolicy θ k * v k

/-- **The expected reward** `J(θ) = ∑_y π_θ(y) r(y)` of the softmax policy. -/
def softmaxReturn (r θ : Y → ℝ) : ℝ := ∑ y, softmaxPolicy θ y * r y

variable [Nonempty Y]

/-- The normalizer of the softmax is positive. -/
theorem softmax_denominator_pos (θ : Y → ℝ) : 0 < ∑ k, Real.exp (θ k) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- Each softmax probability is positive. -/
theorem softmaxPolicy_pos (θ : Y → ℝ) (y : Y) : 0 < softmaxPolicy θ y :=
  div_pos (Real.exp_pos _) (softmax_denominator_pos θ)

/-- **The softmax policy is a probability distribution.** -/
theorem softmaxPolicy_isProbabilityVector (θ : Y → ℝ) : IsProbabilityVector (softmaxPolicy θ) :=
  ⟨fun y => (softmaxPolicy_pos θ y).le, by
    unfold softmaxPolicy
    rw [← sum_div]
    exact div_self (softmax_denominator_pos θ).ne'⟩

/-- A shifted logit `θ k + s v k` has the exponential derivative `exp(θ k + s v k) v k`. -/
theorem hasDerivAt_exp_line (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a + s * b)) (Real.exp (a + t * b) * b) t := by
  have inner : HasDerivAt (fun s : ℝ => a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  exact inner.exp

omit [Nonempty Y] in
/-- The algebra behind the quotient rule for a softmax with weights `e k` and normalizer
`D = ∑ e k`: `(e y / D) (v y - ∑ (e k / D) v k) = (e y v y D - e y ∑ e k v k) / D²`. -/
theorem quotient_rule_algebra (e v : Y → ℝ) (hD : ∑ k, e k ≠ 0) (y : Y) :
    e y / (∑ k, e k) * (v y - ∑ k, e k / (∑ k, e k) * v k)
      = (e y * v y * (∑ k, e k) - e y * ∑ k, e k * v k) / (∑ k, e k) ^ 2 := by
  have : ∑ k, e k / (∑ k, e k) * v k = (∑ k, e k * v k) / ∑ k, e k := by
    simp only [div_mul_eq_mul_div, sum_div]
  rw [this]
  field_simp

/-- **Derivative of one softmax probability along a line of logits**:
`d/ds π_{θ + s v}(y) = π_{θ + s v}(y) · score_v(y)`. -/
theorem hasDerivAt_softmaxPolicy (θ v : Y → ℝ) (y : Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => softmaxPolicy (θ + s • v) y)
      (softmaxPolicy (θ + t • v) y * softmaxScore (θ + t • v) v y) t := by
  have num := hasDerivAt_exp_line (θ y) (v y) t
  have den : HasDerivAt (fun s : ℝ => ∑ k, Real.exp (θ k + s * v k))
      (∑ k, Real.exp (θ k + t * v k) * v k) t :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_exp_line (θ k) (v k) t
  have hD : ∑ k, Real.exp (θ k + t * v k) ≠ 0 :=
    (softmax_denominator_pos (θ + t • v)).ne'
  have quotient := num.div den hD
  convert quotient using 1
  · funext s
    simp [softmaxPolicy]
  · simp only [softmaxScore, softmaxPolicy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact quotient_rule_algebra (fun k => Real.exp (θ k + t * v k)) (fun k => v k) hD y

/-- **The softmax policy gradient in a direction.** The derivative of `J(θ + s v)` in `s` is
the expectation `E_{y ∼ π}[r(y) · score_v(y)]`. This is the score-function identity of
`RLForLLM.ScoreFunction` for the softmax family. -/
theorem hasDerivAt_softmaxReturn (r θ v : Y → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => softmaxReturn r (θ + s • v))
      (∑ y, softmaxPolicy (θ + t • v) y * (r y * softmaxScore (θ + t • v) v y)) t := by
  have hd := hasDerivAt_expectedReward (p := fun s y => softmaxPolicy (θ + s • v) y)
    (dp := fun t y => softmaxPolicy (θ + t • v) y * softmaxScore (θ + t • v) v y) (t := t) r
    (fun y => hasDerivAt_softmaxPolicy θ v y t) (fun y => softmaxPolicy_pos _ y)
  have score_eq : ∀ y, scoreFn (softmaxPolicy (θ + t • v)) (fun y => softmaxPolicy (θ + t • v) y
      * softmaxScore (θ + t • v) v y) y = softmaxScore (θ + t • v) v y := fun y => by
    unfold scoreFn
    field_simp [(softmaxPolicy_pos (θ + t • v) y).ne']
  unfold softmaxReturn
  simpa only [score_eq] using hd

/-- **The softmax scores average to zero**: `E_{y ∼ π_θ}[score_v(y)] = 0`. -/
theorem softmaxScore_expectation (θ v : Y → ℝ) :
    ∑ y, softmaxPolicy θ y * softmaxScore θ v y = 0 := by
  have total := (softmaxPolicy_isProbabilityVector θ).2
  unfold softmaxScore
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, total, one_mul, sub_self]

/-- **Constant baselines are unbiased for the softmax policy**:
`E[(r - b) · score_v] = E[r · score_v]`. -/
theorem softmax_baseline (r θ v : Y → ℝ) (b : ℝ) :
    ∑ y, softmaxPolicy θ y * ((r y - b) * softmaxScore θ v y)
      = ∑ y, softmaxPolicy θ y * (r y * softmaxScore θ v y) := by
  have zero := softmaxScore_expectation θ v
  have split : ∀ y, softmaxPolicy θ y * ((r y - b) * softmaxScore θ v y)
      = softmaxPolicy θ y * (r y * softmaxScore θ v y)
        - b * (softmaxPolicy θ y * softmaxScore θ v y) := fun y => by ring
  simp only [split, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]

variable [DecidableEq Y]

omit [Nonempty Y] in
/-- **The softmax gradient in a coordinate.** In direction `e_k` the gradient is
`π_θ(k) (r(k) - J(θ))`: a response is pushed up when its reward beats the average. -/
theorem softmaxGradient_coord (r θ : Y → ℝ) (k : Y) :
    ∑ y, softmaxPolicy θ y * (r y * softmaxScore θ (Pi.single k 1) y)
      = softmaxPolicy θ k * (r k - softmaxReturn r θ) := by
  have score : ∀ y, softmaxScore θ (Pi.single k 1) y = (if y = k then 1 else 0)
      - softmaxPolicy θ k := fun y => by
    simp [softmaxScore, Pi.single_apply, eq_comm]
  have term : ∀ y, softmaxPolicy θ y * (r y * softmaxScore θ (Pi.single k 1) y)
      = (if y = k then softmaxPolicy θ k * r k else 0)
        - softmaxPolicy θ k * (softmaxPolicy θ y * r y) := fun y => by
    rw [score y]
    split_ifs with h
    · subst h; ring
    · ring
  simp only [term, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  unfold softmaxReturn
  ring

/-- **The softmax policy gradient theorem.** Along the coordinate `e_k`, the expected reward has
derivative `π_θ(k) (r(k) - J(θ))`. -/
theorem hasDerivAt_softmaxReturn_coord (r θ : Y → ℝ) (k : Y) :
    HasDerivAt (fun s : ℝ => softmaxReturn r (θ + s • Pi.single k 1))
      (softmaxPolicy θ k * (r k - softmaxReturn r θ)) 0 := by
  have := hasDerivAt_softmaxReturn r θ (Pi.single k 1) 0
  simpa only [zero_smul, add_zero, softmaxGradient_coord] using this

/-! ### Sanity instance -/

/-- **Sanity check.** Three responses with equal logits and rewards `(0, 1, 10)`. Every
response has probability `1/3`, the expected reward is `11/3`, and the derivative along the
logit of the best response is `19/9`, which is not zero. -/
theorem softmax_sanity :
    softmaxPolicy (0 : Fin 3 → ℝ) 2 = 1 / 3 ∧
    softmaxReturn (![0, 1, 10] : Fin 3 → ℝ) 0 = 11 / 3 ∧
    HasDerivAt (fun s : ℝ => softmaxReturn (![0, 1, 10] : Fin 3 → ℝ) (0 + s • Pi.single 2 1))
      (19 / 9) 0 := by
  have uniform : ∀ y : Fin 3, softmaxPolicy (0 : Fin 3 → ℝ) y = 1 / 3 := fun y => by
    simp [softmaxPolicy]
  have ret : softmaxReturn (![0, 1, 10] : Fin 3 → ℝ) 0 = 11 / 3 := by
    simp [softmaxReturn, uniform, Fin.sum_univ_three]
    norm_num
  refine ⟨uniform 2, ret, ?_⟩
  have := hasDerivAt_softmaxReturn_coord (![0, 1, 10] : Fin 3 → ℝ) 0 2
  rw [uniform, ret] at this
  convert this using 1
  norm_num

end LeanInterp.RLForLLM
