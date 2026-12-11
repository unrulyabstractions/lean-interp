import LeanInterp.Homogenization.Binary

/-!
# Small claims of Appendix B

Two checkable claims of Appendix B.

* **Language generation in the limit (B.3.3).** The paper says a model is *consistent* with a
  target language `K` if `⟨B_K⟩ = 1` "when `E[∂_K] → 0`", where `B_K` is the membership axis of
  `K`. The two conditions are not equivalent. Consistency forces `E[∂_K] = 0`
  (`expectedDeviance_eq_zero_of_default_eq_one`). The converse fails: a model that never
  produces a string of `K` has `E[∂_K] = 0` and `⟨B_K⟩ = 0` (`zero_deviance_not_consistent`).
  So the right reading of consistency is `⟨B_K⟩ = 1`, and `E[∂_K] = 0` is its consequence.
* **A default that no sample realizes (B.7.5).** "The empirical mean always lies inside the convex
  hull of the samples, so the test is distance rather than membership: when the default behavior
  sits at least `ε` from every sample, the trajectories must split into separated modes."
  On one axis this is exact (`exists_samples_on_both_sides`): some sample lies at or below
  `μ - ε` and some at or above `μ + ε`.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y : Type*} [Finite Y]

/-- **Consistency forces zero expected deviance** (Appendix B.3.3). On a binary membership axis,
a default behavior of `1` gives `E[∂] = 0`. -/
theorem expectedDeviance_eq_zero_of_default_eq_one (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (h : defaultBehavior P B 0 = 1) : expectedDeviance P B = 0 := by
  rw [expectedDeviance_binary P B hB, h]; norm_num

/-- **Zero expected deviance does not give consistency** (Appendix B.3.3). If no response lies in
`K`, the membership axis is constantly `0`. Then `E[∂_K] = 0` while `⟨B_K⟩ = 0`, not `1`. The
instance has one response and one axis, so it meets every condition the paper states. -/
theorem zero_deviance_not_consistent :
    ∃ (P : PMF Unit) (B : BehaviorCharacterization Unit 1),
      IsBinaryAxis B ∧ expectedDeviance P B = 0 ∧ defaultBehavior P B 0 = 0 := by
  let B : BehaviorCharacterization Unit 1 := ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hB : IsBinaryAxis B := fun _ => Or.inl rfl
  have hd : defaultBehavior (PMF.pure ()) B 0 = 0 := by
    simp [defaultBehavior, B, expectation_const]
  refine ⟨PMF.pure (), B, hB, ?_, hd⟩
  rw [expectedDeviance_binary _ _ hB, hd]; norm_num

/-- The expectation of a variable that is at most `c` on the support is at most `c`. -/
theorem expectation_le_of_support (P : PMF Y) {f : Y → ℝ} {c : ℝ}
    (h : ∀ y, P y ≠ 0 → f y ≤ c) : expectation P f ≤ c := by
  have := Fintype.ofFinite Y
  rw [← expectation_const P c, expectation_eq_sum, expectation_eq_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg

/-- The expectation of a variable that is at least `c` on the support is at least `c`. -/
theorem le_expectation_of_support (P : PMF Y) {f : Y → ℝ} {c : ℝ}
    (h : ∀ y, P y ≠ 0 → c ≤ f y) : c ≤ expectation P f := by
  have := Fintype.ofFinite Y
  rw [← expectation_const P c, expectation_eq_sum, expectation_eq_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy) ENNReal.toReal_nonneg

/-- **A default far from every sample splits the samples** (Appendix B.7.5, one axis). If every
response in the support scores at least `ε > 0` away from the default `μ`, then some response
scores at most `μ - ε` and some scores at least `μ + ε`. -/
theorem exists_samples_on_both_sides (P : PMF Y) (B : BehaviorCharacterization Y 1) {ε : ℝ}
    (hε : 0 < ε) (hfar : ∀ y, P y ≠ 0 → ε ≤ |B.score y 0 - defaultBehavior P B 0|) :
    (∃ y, P y ≠ 0 ∧ B.score y 0 ≤ defaultBehavior P B 0 - ε) ∧
      ∃ y, P y ≠ 0 ∧ defaultBehavior P B 0 + ε ≤ B.score y 0 := by
  have hmean : expectation P (fun y => B.score y 0) = defaultBehavior P B 0 := rfl
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ y, P y ≠ 0 → defaultBehavior P B 0 + ε ≤ B.score y 0 := by
      intro y hy
      have h1 := hfar y hy
      have h2 := hno y hy
      rcases le_abs'.1 h1 with h | h <;> linarith
    have := le_expectation_of_support P hall
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ y, P y ≠ 0 → B.score y 0 ≤ defaultBehavior P B 0 - ε := by
      intro y hy
      have h1 := hfar y hy
      have h2 := hno y hy
      rcases le_abs'.1 h1 with h | h <;> linarith
    have := expectation_le_of_support P hall
    linarith

end LeanInterp.Homogenization
