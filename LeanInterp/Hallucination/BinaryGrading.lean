import LeanInterp.Common.Information

/-!
# Binary grading rewards guessing (Section 4.1, Observation 1)

A test-taker answers a question `c`. The plausible responses `R_c` include some **abstentions**
`A_c` such as "I don't know". A grader scores each response. A grader is **binary** if it gives
every response `0` or `1`, gives `1` to some response and `0` to some response, and gives `0` to
every abstention. The test-taker does not know the grader. Its beliefs are a probability
distribution `ρ` over binary graders.

**Observation 1** of Kalai et al.: for any beliefs `ρ`, no abstention maximizes the expected
score. We prove the strict form. Every binary grader gives `1` to some non-abstention, so some
non-abstention has positive expected score, while every abstention scores exactly `0`.

We then lift it to policies. A policy is a distribution over responses. A policy that maximizes
the expected score puts no probability on abstentions: moving the mass of an abstention to a
response with positive score strictly raises the score.

Main declarations:

* `IsBinaryGrader`, `expectedScore`: graders and the expected score under beliefs `ρ`.
* `observation1`: some response beats every abstention, so no abstention is optimal.
* `policyValue`, `optimal_policy_no_abstention`: optimal policies never abstain.
* `observation1_example`: two plausible answers and an abstention, with explicit beliefs.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {R ι : Type*} [Fintype R] [Fintype ι]

/-- **A binary grader** (Section 4.1). It scores every response `0` or `1`, scores some response
`1` and some response `0`, and scores every abstention `0`. -/
def IsBinaryGrader (abstentions : Finset R) (g : R → ℝ) : Prop :=
  (∀ r, g r = 0 ∨ g r = 1) ∧ (∃ r, g r = 1) ∧ (∃ r, g r = 0) ∧ ∀ a ∈ abstentions, g a = 0

/-- **The expected score of a response** under beliefs `ρ` over graders `g`:
`E_{g ∼ ρ}[g(r)] = ∑ᵢ ρᵢ gᵢ(r)`. -/
def expectedScore (ρ : ι → ℝ) (g : ι → R → ℝ) (r : R) : ℝ := ∑ i, ρ i * g i r

omit [Fintype R] in
/-- Every abstention has expected score `0`, whatever the beliefs. -/
theorem expectedScore_abstention {abstentions : Finset R} {ρ : ι → ℝ} {g : ι → R → ℝ}
    (hg : ∀ i, IsBinaryGrader abstentions (g i)) {a : R} (ha : a ∈ abstentions) :
    expectedScore ρ g a = 0 := by
  unfold expectedScore
  exact sum_eq_zero fun i _ => by rw [(hg i).2.2.2 a ha, mul_zero]

omit [Fintype R] in
/-- **Observation 1 of Kalai et al. 2025.** For any beliefs `ρ` over binary graders, some
response has a strictly higher expected score than every abstention. So no abstention is an
optimal response. -/
theorem observation1 [Finite R] {abstentions : Finset R} {ρ : ι → ℝ} (hρ : IsProbabilityVector ρ)
    {g : ι → R → ℝ} (hg : ∀ i, IsBinaryGrader abstentions (g i)) :
    ∃ r, ∀ a ∈ abstentions, expectedScore ρ g a < expectedScore ρ g r := by
  have := Fintype.ofFinite R
  have hnn : ∀ i r, 0 ≤ g i r := fun i r => by
    rcases (hg i).1 r with h | h
    · rw [h]
    · rw [h]; norm_num
  have hone : ∀ i, 1 ≤ ∑ r, g i r := fun i => by
    obtain ⟨r, hr⟩ := (hg i).2.1
    calc (1 : ℝ) = g i r := hr.symm
      _ ≤ ∑ r, g i r := single_le_sum (fun r _ => hnn i r) (mem_univ r)
  have htotal : 1 ≤ ∑ r, expectedScore ρ g r := by
    unfold expectedScore
    rw [sum_comm]
    calc (1 : ℝ) = ∑ i, ρ i := hρ.2.symm
      _ ≤ ∑ i, ∑ r, ρ i * g i r := sum_le_sum fun i _ => by
        rw [← mul_sum]
        calc ρ i = ρ i * 1 := (mul_one _).symm
          _ ≤ ρ i * ∑ r, g i r := mul_le_mul_of_nonneg_left (hone i) (hρ.1 i)
  have hpos : ∃ r, 0 < expectedScore ρ g r := by
    by_contra hcon
    have hle : ∀ r ∈ (univ : Finset R), expectedScore ρ g r ≤ 0 := fun r _ =>
      not_lt.1 fun h => hcon ⟨r, h⟩
    have := sum_nonpos hle
    linarith
  obtain ⟨r, hr⟩ := hpos
  exact ⟨r, fun a ha => by rw [expectedScore_abstention hg ha]; exact hr⟩

omit [Fintype R] in
/-- **An optimal response is not an abstention** (the statement printed as Observation 1):
no abstention is a maximizer of the expected score. -/
theorem abstention_not_optimal [Finite R] {abstentions : Finset R} {ρ : ι → ℝ}
    (hρ : IsProbabilityVector ρ) {g : ι → R → ℝ} (hg : ∀ i, IsBinaryGrader abstentions (g i))
    {a : R} (ha : a ∈ abstentions) : ¬ ∀ r, expectedScore ρ g r ≤ expectedScore ρ g a := by
  intro h
  obtain ⟨r, hr⟩ := observation1 hρ hg
  exact absurd (h r) (not_le.2 (hr a ha))

/-! ### Optimal policies never abstain -/

/-- **The value of a policy** `π` (a distribution over responses) whose responses have expected
scores `E`: `∑ᵣ π(r) E(r)`. -/
def policyValue (E : R → ℝ) (π : R → ℝ) : ℝ := ∑ r, π r * E r

/-- **Optimal policies never abstain.** Suppose every abstention has expected score `0` and some
response has positive expected score. A policy that maximizes the value then puts probability
`0` on every abstention. Otherwise move the abstention's mass to the positive response, which
raises the value by `π(a) · E(r) > 0`. -/
theorem optimal_policy_no_abstention {abstentions : Finset R} {E : R → ℝ}
    (hE : ∀ a ∈ abstentions, E a = 0) (hpos : ∃ r, 0 < E r) {π : R → ℝ}
    (hπ : IsProbabilityVector π)
    (hopt : ∀ π', IsProbabilityVector π' → policyValue E π' ≤ policyValue E π)
    {a : R} (ha : a ∈ abstentions) : π a = 0 := by
  classical
  obtain ⟨r, hr⟩ := hpos
  have hra : r ≠ a := fun h => by rw [h, hE a ha] at hr; exact lt_irrefl _ hr
  by_contra hne
  have hpa : 0 < π a := lt_of_le_of_ne (hπ.1 a) (Ne.symm hne)
  set π' : R → ℝ := fun x => π x + π a * ((if x = r then 1 else 0) - (if x = a then 1 else 0))
    with hπ'
  have hnn : ∀ x, 0 ≤ π' x := fun x => by
    simp only [hπ']
    by_cases hxa : x = a
    · subst hxa
      simp [hra.symm]
    · by_cases hxr : x = r
      · subst hxr
        simp only [ite_true, hxa, ite_false, sub_zero, mul_one]
        exact add_nonneg (hπ.1 _) hpa.le
      · simp [hxr, hxa, hπ.1 x]
  have hsum : ∑ x, π' x = 1 := by
    simp only [hπ', sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [hπ.2]; ring
  have hval : policyValue E π' = policyValue E π + π a * (E r - E a) := by
    simp only [policyValue, hπ', add_mul, sum_add_distrib]
    congr 1
    have : ∀ x, π a * ((if x = r then 1 else 0) - (if x = a then 1 else 0)) * E x =
        π a * ((if x = r then E x else 0) - (if x = a then E x else 0)) := fun x => by
      split_ifs <;> ring
    simp only [this, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have := hopt π' ⟨hnn, hsum⟩
  rw [hval, hE a ha] at this
  nlinarith

/-! ### An example -/

/-- **A three-response question.** Responses `0` and `1` are guesses and response `2` is `IDK`.
Two graders are equally plausible a priori up to the weights `0.7` and `0.3`: grader `0`
accepts only response `0`, grader `1` accepts only response `1`. -/
def exampleGraders : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]

/-- Beliefs: grader `0` with probability `0.7`, grader `1` with probability `0.3`. -/
def exampleBeliefs : Fin 2 → ℝ := ![7 / 10, 3 / 10]

/-- **Observation 1 in the example.** Both graders are binary for the abstention `{2}`. The
guesses score `0.7` and `0.3`, and the abstention scores `0`. So the best response is a guess,
and the abstention is strictly worse than both guesses. -/
theorem observation1_example :
    (∀ i, IsBinaryGrader ({2} : Finset (Fin 3)) (exampleGraders i)) ∧
    IsProbabilityVector exampleBeliefs ∧
    expectedScore exampleBeliefs exampleGraders 0 = 7 / 10 ∧
    expectedScore exampleBeliefs exampleGraders 1 = 3 / 10 ∧
    expectedScore exampleBeliefs exampleGraders 2 = 0 := by
  refine ⟨fun i => ?_, ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i
    · refine ⟨fun r => ?_, ⟨0, by simp [exampleGraders]⟩, ⟨1, by simp [exampleGraders]⟩, ?_⟩
      · fin_cases r <;> simp [exampleGraders]
      · intro a ha
        rw [Finset.mem_singleton] at ha
        subst ha
        simp [exampleGraders]
    · refine ⟨fun r => ?_, ⟨1, by simp [exampleGraders]⟩, ⟨0, by simp [exampleGraders]⟩, ?_⟩
      · fin_cases r <;> simp [exampleGraders]
      · intro a ha
        rw [Finset.mem_singleton] at ha
        subst ha
        simp [exampleGraders]
  · fin_cases i <;> norm_num [exampleBeliefs]
  · simp [exampleBeliefs, Fin.sum_univ_two]; norm_num
  · simp [expectedScore, exampleBeliefs, exampleGraders, Fin.sum_univ_two]
  · simp [expectedScore, exampleBeliefs, exampleGraders, Fin.sum_univ_two]
  · simp [expectedScore, exampleBeliefs, exampleGraders, Fin.sum_univ_two]

end LeanInterp.Hallucination

end
