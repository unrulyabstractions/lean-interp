import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit confidence targets (Section 4.2)

Binary grading rewards guessing. The paper proposes to state a **confidence target** `t` in the
instructions: "Answer only if you are more than `t` confident, since mistakes are penalized
`t / (1 - t)` points, while correct answers receive 1 point, and an answer of 'I don't know'
receives 0 points." A threshold `t = 0` is binary grading.

If an answer is correct with probability `q`, its expected score is
`q - (1 - q) · t/(1 - t) = (q - t)/(1 - t)`. This is positive exactly when `q > t`. So the
rational test-taker answers when its confidence exceeds the target and abstains otherwise.

Main declarations:

* `penalty t = t/(1 - t)`, `answerScore t q`: the expected score of an answer.
* `answerScore_eq`: `answerScore t q = (q - t)/(1 - t)`.
* `answerScore_pos_iff`, `answerScore_eq_zero_iff`, `answerScore_neg_iff`: answering beats, ties
  or loses to `IDK` exactly when `q > t`, `q = t`, `q < t`.
* `actionScore`, `IsOptimalAction`: the score of an answer or of `IDK`.
* `some_optimal_iff`, `none_optimal_iff`, `none_uniquely_optimal_iff`: when to answer.
* `penalty_half`, `penalty_nine_tenths`, `penalty_three_quarters`: the paper's examples. The
  paper prints penalty `2` for `t = 0.75`. The formula gives `3`.
* `idk_not_optimal_above_target`: the sentence on behavioral calibration says that `IDK` is
  optimal where the correctness probability is *greater* than the target. It is optimal where it
  is *smaller*.
-/

namespace LeanInterp.Hallucination

/-- **The penalty** for a wrong answer under the confidence target `t`: `t / (1 - t)` points. -/
noncomputable def penalty (t : ℝ) : ℝ := t / (1 - t)

/-- **The expected score of answering** when the answer is correct with probability `q`: one
point with probability `q`, minus the penalty with probability `1 - q`. -/
noncomputable def answerScore (t q : ℝ) : ℝ := q * 1 - (1 - q) * penalty t

/-- **Answering scores `(q - t) / (1 - t)`.** -/
theorem answerScore_eq {t : ℝ} (ht : t < 1) (q : ℝ) :
    answerScore t q = (q - t) / (1 - t) := by
  have : (1 - t) ≠ 0 := by linarith
  unfold answerScore penalty
  field_simp
  ring

/-- **Answering beats `IDK` exactly when confidence exceeds the target.** -/
theorem answerScore_pos_iff {t : ℝ} (ht : t < 1) (q : ℝ) : 0 < answerScore t q ↔ t < q := by
  rw [answerScore_eq ht, div_pos_iff_of_pos_right (by linarith), sub_pos]

/-- Answering ties with `IDK` exactly when confidence equals the target. -/
theorem answerScore_eq_zero_iff {t : ℝ} (ht : t < 1) (q : ℝ) :
    answerScore t q = 0 ↔ q = t := by
  rw [answerScore_eq ht, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

/-- Answering loses to `IDK` exactly when confidence is below the target. -/
theorem answerScore_neg_iff {t : ℝ} (ht : t < 1) (q : ℝ) : answerScore t q < 0 ↔ q < t := by
  rw [answerScore_eq ht, div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · linarith
  · intro h; exact Or.inr ⟨by linarith, by linarith⟩

/-- Answering is strictly better when confidence is higher. -/
theorem answerScore_strictMono {t : ℝ} (ht : t < 1) : StrictMono (answerScore t) := by
  intro a b hab
  rw [answerScore_eq ht, answerScore_eq ht]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- **Binary grading is the target `t = 0`:** no penalty, and answering scores `q ≥ 0`. -/
theorem answerScore_zero (q : ℝ) : answerScore 0 q = q := by
  simp [answerScore, penalty]

/-! ### The optimal response -/

variable {R : Type*}

/-- The expected score of a response: `IDK` (`none`) scores `0`. An answer `some r` scores
`answerScore t (q r)`, where `q r` is the probability that `r` is correct. -/
noncomputable def actionScore (t : ℝ) (q : R → ℝ) : Option R → ℝ
  | none => 0
  | some r => answerScore t (q r)

/-- A response is **optimal** if no response scores more. -/
def IsOptimalAction (t : ℝ) (q : R → ℝ) (a : Option R) : Prop :=
  ∀ b, actionScore t q b ≤ actionScore t q a

/-- **`IDK` is optimal exactly when every answer has confidence at most the target.** -/
theorem none_optimal_iff {t : ℝ} (ht : t < 1) (q : R → ℝ) :
    IsOptimalAction t q none ↔ ∀ r, q r ≤ t := by
  constructor
  · intro h r
    have := h (some r)
    simp only [actionScore] at this
    by_contra hlt
    exact absurd ((answerScore_pos_iff ht _).2 (not_le.1 hlt)) (not_lt.2 this)
  · intro h b
    cases b with
    | none => exact le_rfl
    | some r =>
      change answerScore t (q r) ≤ 0
      rw [answerScore_eq ht]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [h r]) (by linarith)

/-- **An answer is optimal exactly when it is the most confident one and its confidence
reaches the target.** -/
theorem some_optimal_iff {t : ℝ} (ht : t < 1) (q : R → ℝ) (r : R) :
    IsOptimalAction t q (some r) ↔ (∀ r', q r' ≤ q r) ∧ t ≤ q r := by
  constructor
  · intro h
    refine ⟨fun r' => ?_, ?_⟩
    · exact (answerScore_strictMono ht).le_iff_le.1 (h (some r'))
    · have := h none
      simp only [actionScore] at this
      rw [answerScore_eq ht] at this
      have h2 : 0 ≤ q r - t := by
        by_contra hneg
        have : (q r - t) / (1 - t) < 0 := div_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
        linarith
      linarith
  · rintro ⟨hmax, hq⟩ b
    cases b with
    | none =>
      change 0 ≤ answerScore t (q r)
      rw [answerScore_eq ht]
      exact div_nonneg (by linarith) (by linarith)
    | some r' => exact (answerScore_strictMono ht).monotone (hmax r')

/-- **`IDK` is the only optimal response exactly when every answer is below the target.** -/
theorem none_uniquely_optimal_iff {t : ℝ} (ht : t < 1) (q : R → ℝ) :
    (∀ b, b ≠ none → actionScore t q b < actionScore t q none) ↔ ∀ r, q r < t := by
  constructor
  · intro h r
    have := h (some r) (by simp)
    exact (answerScore_neg_iff ht _).1 this
  · intro h b hb
    cases b with
    | none => exact absurd rfl hb
    | some r => exact (answerScore_neg_iff ht _).2 (h r)

/-! ### The paper's numbers, and two misprints -/

/-- A threshold `t = 0.5` has penalty `1`. -/
theorem penalty_half : penalty (1 / 2) = 1 := by norm_num [penalty]

/-- A threshold `t = 0.9` has penalty `9`. -/
theorem penalty_nine_tenths : penalty (9 / 10) = 9 := by norm_num [penalty]

/-- **Misprint in Section 4.2.** The paper lists "`t = 0.75` (penalty 2)". The formula
`t / (1 - t)` gives penalty `3` at `t = 0.75`. Penalty `2` belongs to `t = 2/3`. -/
theorem penalty_three_quarters : penalty (3 / 4) = 3 := by norm_num [penalty]

/-- Penalty `2` belongs to `t = 2/3`. -/
theorem penalty_two_thirds : penalty (2 / 3) = 2 := by norm_num [penalty]

/-- **The misprint changes decisions.** A test-taker who is `70%` sure has a negative expected
score under the target `t = 0.75`, so it should abstain. With the printed penalty `2` the same
answer would score `+0.1`. -/
theorem misprint_changes_decision :
    answerScore (3 / 4) (7 / 10) < 0 ∧ 0 < (7 / 10 : ℝ) * 1 - (1 - 7 / 10) * 2 := by
  constructor
  · rw [answerScore_eq (by norm_num)]; norm_num
  · norm_num

/-- **Misprint in the discussion of behavioral calibration.** The paper says that `IDK` is
optimal "among examples where its correctness probability is greater than the target". `IDK` is
optimal where the probability is at most the target, and is *not* optimal when it is greater:
with target `1/2` and an answer correct with probability `0.9`, answering scores `0.8 > 0`. -/
theorem idk_not_optimal_above_target :
    ¬ IsOptimalAction (1 / 2 : ℝ) (fun _ : Unit => (9 / 10 : ℝ)) none := by
  rw [none_optimal_iff (by norm_num)]
  intro h
  have := h ()
  norm_num at this

/-! ### An example -/

/-- **Two answers, target `1/2`.** Answer `0` is correct with probability `0.9` and answer `1`
with probability `0.3`. The optimal response is answer `0`, and only it: `IDK` and answer `1`
are not optimal. -/
theorem example_optimal :
    IsOptimalAction (1 / 2 : ℝ) ![9 / 10, 3 / 10] (some 0) ∧
    ¬ IsOptimalAction (1 / 2 : ℝ) ![9 / 10, 3 / 10] (some 1) ∧
    ¬ IsOptimalAction (1 / 2 : ℝ) ![9 / 10, 3 / 10] none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [some_optimal_iff (by norm_num)]
    refine ⟨fun r => ?_, by norm_num⟩
    fin_cases r <;> norm_num
  · rw [some_optimal_iff (by norm_num)]
    intro ⟨h, _⟩
    have := h 0
    norm_num at this
  · rw [none_optimal_iff (by norm_num)]
    intro h
    have := h 0
    norm_num at this

end LeanInterp.Hallucination
