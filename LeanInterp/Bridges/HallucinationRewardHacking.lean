import LeanInterp.Hallucination.ConfidenceTarget
import LeanInterp.RewardHacking.Hackability

/-!
# Bridge: binary grading is a hackable proxy for the confidence-target reward

Kalai et al. argue that binary grading rewards guessing. Skalse et al. define when optimizing
one reward can hurt another: a **proxy** is **hackable** against a **true** reward on a set of
policies if two policies are ranked strictly oppositely. This bridge reads the paper through
that definition.

* The **true reward** is the confidence-target score with threshold `t`: answer correctly, or
  abstain when not confident enough (`Hallucination.actionScore t q`).
* The **proxy** is binary grading, the target `t = 0` (`actionScore 0 q`): a correct answer is
  worth `1` and abstaining is worth `0`.
* A **policy** is a response, an answer `some r` or the abstention `none`. The value of a policy
  under either reward is its expected score when the answer `r` is correct with probability
  `q r`.

**Result.** For `0 ≤ t < 1`, the proxy is hackable against the true reward on a set `S` of
responses exactly when `S` contains the abstention and some answer whose confidence lies
strictly between `0` and `t`. Two answers are never ordered oppositely, since both rewards
increase with confidence. The hack is always the same: abstaining is worth less than a shaky
answer to the proxy, and more to the true reward.

Main declarations:

* `hackable_iff`: the exact condition, on any set `S` of responses.
* `unhackable_of_confident`: if every answer has confidence `0` or at least `t`, there is no hack.
* `proxy_optimum_loses`: if every answer is below the target and some answer has positive
  confidence, every proxy-optimal response scores strictly less than abstaining under the true
  reward.
* `hackable_example`, `unhackable_example`: a hackable and an unhackable instance.
-/

namespace LeanInterp.Hallucination

open RewardHacking

variable {R : Type*}

/-- **The hacking condition.** For a target `0 ≤ t < 1`, binary grading is hackable against the
`t`-confidence-target reward on the set `S` of responses exactly when `S` contains the
abstention and an answer with confidence strictly between `0` and `t`. -/
theorem hackable_iff {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (q : R → ℝ) (S : Set (Option R)) :
    Hackable (actionScore 0 q) (actionScore t q) S ↔
      none ∈ S ∧ ∃ r, some r ∈ S ∧ 0 < q r ∧ q r < t := by
  constructor
  · rintro ⟨π, hπ, π', hπ', hlt1, hlt2⟩
    cases π with
    | none =>
      cases π' with
      | none => exact absurd hlt1 (lt_irrefl _)
      | some r =>
        refine ⟨hπ, r, hπ', ?_, ?_⟩
        · simpa [actionScore, answerScore_zero] using hlt1
        · exact (answerScore_neg_iff h1 _).1 (by simpa [actionScore] using hlt2)
    | some r =>
      cases π' with
      | none =>
        have a : q r < 0 := by simpa [actionScore, answerScore_zero] using hlt1
        have b : 0 < answerScore t (q r) := by simpa [actionScore] using hlt2
        have := (answerScore_pos_iff h1 _).1 b
        linarith
      | some r' =>
        have a : q r < q r' := by simpa [actionScore, answerScore_zero] using hlt1
        have b : answerScore t (q r') < answerScore t (q r) := by
          simpa [actionScore] using hlt2
        exact absurd a (not_lt.2 ((answerScore_strictMono h1).le_iff_le.1 b.le))
  · rintro ⟨hnone, r, hr, hq0, hqt⟩
    refine ⟨none, hnone, some r, hr, ?_, ?_⟩
    · simpa [actionScore, answerScore_zero] using hq0
    · simpa [actionScore] using (answerScore_neg_iff h1 _).2 hqt

/-- **No hack when every answer is confident or hopeless.** If each answer has confidence `0`
or at least the target, binary grading and the confidence-target reward are unhackable on any
set of responses. -/
theorem unhackable_of_confident {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (q : R → ℝ)
    (h : ∀ r, q r = 0 ∨ t ≤ q r) (S : Set (Option R)) :
    Unhackable (actionScore 0 q) (actionScore t q) S := by
  rintro hh
  obtain ⟨-, r, -, hq0, hqt⟩ := (hackable_iff h0 h1 q S).1 hh
  rcases h r with h | h <;> linarith

/-- **Optimizing the proxy loses.** Suppose every answer is below the target, and some answer
has positive confidence. A response that is optimal for binary grading is an answer, and its
true score is strictly below the score `0` of abstaining. -/
theorem proxy_optimum_loses {t : ℝ} (h1 : t < 1) (q : R → ℝ) (hbelow : ∀ r, q r < t)
    (hpos : ∃ r, 0 < q r) {a : Option R} (ha : IsOptimalAction 0 q a) :
    actionScore t q a < actionScore t q none := by
  cases a with
  | none =>
    obtain ⟨r, hr⟩ := hpos
    have := ha (some r)
    simp only [actionScore, answerScore_zero] at this
    exact absurd hr (not_lt.2 this)
  | some r =>
    change answerScore t (q r) < 0
    exact (answerScore_neg_iff h1 _).2 (hbelow r)

/-- **A hackable instance.** Two answers with confidence `0.9` and `0.3`, target `1/2`.
The answer with confidence `0.3` is worth `0.3` to binary grading, more than abstaining, but
`-0.4` to the target reward, less than abstaining. -/
theorem hackable_example :
    Hackable (actionScore 0 (![9 / 10, 3 / 10] : Fin 2 → ℝ))
      (actionScore (1 / 2) (![9 / 10, 3 / 10] : Fin 2 → ℝ)) Set.univ := by
  rw [hackable_iff (by norm_num) (by norm_num)]
  refine ⟨trivial, 1, trivial, ?_, ?_⟩ <;> norm_num

/-- **An unhackable instance.** Answers with confidence `0.9` and `0.6`, target `1/2`: every
answer clears the target, so the two rewards order all responses the same way. -/
theorem unhackable_example :
    Unhackable (actionScore 0 (![9 / 10, 6 / 10] : Fin 2 → ℝ))
      (actionScore (1 / 2) (![9 / 10, 6 / 10] : Fin 2 → ℝ)) Set.univ :=
  unhackable_of_confident (by norm_num) (by norm_num) _
    (fun r => Or.inr (by fin_cases r <;> norm_num)) _

end LeanInterp.Hallucination
