import LeanInterp.Homogenization.Axes

/-!
# Binary axes: median, mode, Gini-Simpson, and the toxicity example (Sections 4.2.1, 5 and B.3)

Take one behavior axis whose score is `0` or `1` on every response. Its default behavior `μ` is
the probability that a response scores `1`. In the code, `μ` is `defaultBehavior P B 0`, and the
trailing `0` is the index of the only axis, not a score.

* Section 4.2.1 says the median and the mode of such an axis are thresholds of the same share.
  We prove it (`isMedianValue_iff`, `isModeValue_iff`). Both are `1` when `μ ≥ 1/2` and `0` when
  `μ ≤ 1/2`. So `μ` can change while the median and the mode stay at `0`
  (`median_mode_blind_below_half`).
* Appendix B.3.1 says the expected deviance is the Gini-Simpson index `2 μ (1 − μ)`. This is
  the probability that two independent draws differ, `1 − μ² − (1 − μ)²`
  (`expectedDeviance_binary`). A response scoring `0` has deviance `μ`, and one scoring `1`
  has deviance `1 − μ`.
* Section 5 gives a toxicity scorer that is `0` or `1`, for example with default `0.5`. No
  sample matches the default (`no_response_scores_default`). A one-axis characterization has
  profile entropy `0`,
  yet its expected deviance can be as large as one half (`one_axis_entropy_zero_deviance_pos`).

## Main declarations

* `IsBinaryAxis`, `probScore`, `IsMedianValue`, `IsModeValue`.
* `isMedianValue_iff`, `isModeValue_iff`, `median_mode_blind_below_half`.
* `expectedDeviance_binary`, `devianceVariance_binary`.
* `no_response_scores_default`, `one_axis_entropy_zero_deviance_pos`.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y : Type*} [Finite Y]

/-- A one-axis characterization is **binary** when every score is `0` or `1`. -/
def IsBinaryAxis (B : BehaviorCharacterization Y 1) : Prop :=
  ∀ y, B.score y 0 = 0 ∨ B.score y 0 = 1

/-- The probability that the score satisfies a property `p`. -/
noncomputable def probScore (P : PMF Y) (B : BehaviorCharacterization Y 1) (p : ℝ → Prop)
    [DecidablePred p] : ℝ :=
  expectation P fun y => if p (B.score y 0) then 1 else 0

/-- **Median value** `c`: at least half of the mass lies at or below `c` and at least half lies
at or above `c`. -/
def IsMedianValue (P : PMF Y) (B : BehaviorCharacterization Y 1) (c : ℝ) : Prop :=
  1 / 2 ≤ probScore P B (· ≤ c) ∧ 1 / 2 ≤ probScore P B (c ≤ ·)

/-- **Mode value** `c` among the values `0` and `1`: no other value has more mass. -/
def IsModeValue (P : PMF Y) (B : BehaviorCharacterization Y 1) (c : ℝ) : Prop :=
  ∀ c' ∈ ({0, 1} : Set ℝ), probScore P B (· = c') ≤ probScore P B (· = c)

omit [Finite Y] in
/-- On a binary axis the probability of scoring `1` is the default behavior `μ`. -/
theorem probScore_eq_one (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) :
    probScore P B (· = 1) = defaultBehavior P B 0 := by
  unfold probScore defaultBehavior
  congr 1; funext y
  rcases hB y with h | h <;> simp [h]

/-- On a binary axis the probability of scoring `0` is `1 − μ`. -/
theorem probScore_eq_zero (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) :
    probScore P B (· = 0) = 1 - defaultBehavior P B 0 := by
  have h : (fun y => if B.score y 0 = 0 then (1 : ℝ) else 0) =
      fun y => 1 + (-1) * B.score y 0 := by
    funext y; rcases hB y with h | h <;> simp [h]
  unfold probScore
  rw [h, expectation_add', expectation_const, expectation_const_mul]
  simp [defaultBehavior]
  ring

omit [Finite Y] in
/-- Every score is at most `1`, so the event `score ≤ 1` has probability `1`. -/
theorem probScore_le_one (P : PMF Y) (B : BehaviorCharacterization Y 1) :
    probScore P B (· ≤ 1) = 1 := by
  unfold probScore
  have : (fun y => if B.score y 0 ≤ 1 then (1 : ℝ) else 0) = fun _ => 1 := by
    funext y; simp [(B.score_mem y 0).2]
  rw [this, expectation_const]

omit [Finite Y] in
/-- Every score is at least `0`, so the event `0 ≤ score` has probability `1`. -/
theorem probScore_zero_le (P : PMF Y) (B : BehaviorCharacterization Y 1) :
    probScore P B (0 ≤ ·) = 1 := by
  unfold probScore
  have : (fun y => if 0 ≤ B.score y 0 then (1 : ℝ) else 0) = fun _ => 1 := by
    funext y; simp [(B.score_mem y 0).1]
  rw [this, expectation_const]

/-- The event `score ≤ 0` has probability `1 − μ` on a binary axis. -/
theorem probScore_le_zero (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) :
    probScore P B (· ≤ 0) = 1 - defaultBehavior P B 0 := by
  rw [← probScore_eq_zero P B hB]
  unfold probScore; congr 1; funext y
  rcases hB y with h | h <;> simp [h]

omit [Finite Y] in
/-- The event `1 ≤ score` has probability `μ` on a binary axis. -/
theorem probScore_one_le (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B) :
    probScore P B (1 ≤ ·) = defaultBehavior P B 0 := by
  rw [← probScore_eq_one P B hB]
  unfold probScore; congr 1; funext y
  rcases hB y with h | h <;> simp [h]

/-- **The median of a binary axis is a threshold of the share `μ`** (Section 4.2.1). The value `1`
is a median exactly when `μ ≥ 1/2`, and the value `0` exactly when `μ ≤ 1/2`. -/
theorem isMedianValue_iff (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B)
    {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsMedianValue P B c ↔
      (c = 1 ∧ 1 / 2 ≤ defaultBehavior P B 0) ∨ (c = 0 ∧ defaultBehavior P B 0 ≤ 1 / 2) := by
  rcases hc with rfl | rfl
  · unfold IsMedianValue
    rw [probScore_le_zero P B hB, probScore_zero_le P B]
    constructor
    · rintro ⟨h, -⟩; right; exact ⟨rfl, by linarith⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · norm_num at h
      · exact ⟨by linarith, by norm_num⟩
  · unfold IsMedianValue
    rw [probScore_le_one P B, probScore_one_le P B hB]
    constructor
    · rintro ⟨-, h⟩; left; exact ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact ⟨by norm_num, h⟩
      · norm_num at h

/-- **The mode of a binary axis is a threshold of the same share `μ`** (Section 4.2.1). -/
theorem isModeValue_iff (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B)
    {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsModeValue P B c ↔
      (c = 1 ∧ 1 / 2 ≤ defaultBehavior P B 0) ∨ (c = 0 ∧ defaultBehavior P B 0 ≤ 1 / 2) := by
  have h1 := probScore_eq_one P B hB
  have h0 := probScore_eq_zero P B hB
  rcases hc with rfl | rfl
  · constructor
    · intro h
      have := h 1 (by simp)
      right; exact ⟨rfl, by linarith⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · norm_num at h
      · rintro c' (rfl | rfl)
        · exact le_rfl
        · rw [h1, h0]; linarith
  · constructor
    · intro h
      have := h 0 (by simp)
      left; exact ⟨rfl, by linarith⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · rintro c' (rfl | rfl)
        · rw [h1, h0]; linarith
        · exact le_rfl
      · norm_num at h

/-- **Median and mode name the same value** on a binary axis, for every share `μ`. -/
theorem isMedianValue_iff_isModeValue (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsMedianValue P B c ↔ IsModeValue P B c := by
  rw [isMedianValue_iff P B hB hc, isModeValue_iff P B hB hc]

/-- **Sub-majority movements are invisible to the median and the mode** (Section 4.2.1). If the
share `μ` stays strictly below one half at two prompts, both statistics read `0` at both, even
when the means differ. -/
theorem median_mode_blind_below_half (P Q : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (hP : defaultBehavior P B 0 < 1 / 2)
    (hQ : defaultBehavior Q B 0 < 1 / 2) :
    (IsMedianValue P B 0 ∧ IsMedianValue Q B 0 ∧ IsModeValue P B 0 ∧ IsModeValue Q B 0) ∧
      ¬ IsMedianValue P B 1 ∧ ¬ IsMedianValue Q B 1 := by
  have key : ∀ R : PMF Y, defaultBehavior R B 0 < 1 / 2 →
      IsMedianValue R B 0 ∧ IsModeValue R B 0 ∧ ¬ IsMedianValue R B 1 := by
    intro R hR
    refine ⟨?_, ?_, ?_⟩
    · rw [isMedianValue_iff R B hB (Or.inl rfl)]; right; exact ⟨rfl, hR.le⟩
    · rw [isModeValue_iff R B hB (Or.inl rfl)]; right; exact ⟨rfl, hR.le⟩
    · rw [isMedianValue_iff R B hB (Or.inr rfl)]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · norm_num at h
  obtain ⟨a1, a2, a3⟩ := key P hP
  obtain ⟨b1, b2, b3⟩ := key Q hQ
  exact ⟨⟨a1, b1, a2, b2⟩, a3, b3⟩

/-! ### Appendix B.3.1 and the toxicity example -/

/-- On a binary axis the deviance is `μ + (1 − 2μ) z`, where `z` is the score. -/
theorem localDeviance_binary (P : PMF Y) (B : BehaviorCharacterization Y 1) (hB : IsBinaryAxis B)
    (y : Y) :
    localDeviance P B y =
      defaultBehavior P B 0 + (1 - 2 * defaultBehavior P B 0) * B.score y 0 := by
  rw [localDeviance, deviance_one_axis]
  rcases hB y with h | h <;> rw [h]
  · simp [abs_of_nonneg (defaultBehavior_mem_Icc P B 0).1]
  · rw [abs_of_nonneg (by linarith [(defaultBehavior_mem_Icc P B 0).2])]; ring

/-- **Expected deviance of a binary axis is the Gini-Simpson index** (Appendix B.3.1):
`E[∂] = 2 μ (1 − μ)`. -/
theorem expectedDeviance_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) :
    expectedDeviance P B = 2 * defaultBehavior P B 0 * (1 - defaultBehavior P B 0) := by
  unfold expectedDeviance
  rw [show localDeviance P B = fun y => defaultBehavior P B 0 +
      (1 - 2 * defaultBehavior P B 0) * B.score y 0 from funext (localDeviance_binary P B hB),
    expectation_add', expectation_const, expectation_const_mul]
  simp only [defaultBehavior]
  ring

/-- **Variance of the deviance of a binary axis:** `Var[∂] = μ (1 − μ) (1 − 2μ)²`. It vanishes at
`μ = 1/2`, where every response has the same deviance `1/2`. -/
theorem devianceVariance_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) :
    devianceVariance P B =
      defaultBehavior P B 0 * (1 - defaultBehavior P B 0) *
        (1 - 2 * defaultBehavior P B 0) ^ 2 := by
  have hsq : (fun y => localDeviance P B y ^ 2) = fun y =>
      defaultBehavior P B 0 ^ 2 + (1 - 2 * defaultBehavior P B 0) * B.score y 0 := by
    funext y
    rw [localDeviance_binary P B hB]
    rcases hB y with h | h <;> rw [h] <;> ring
  unfold devianceVariance
  rw [hsq, expectation_add', expectation_const, expectation_const_mul,
    expectedDeviance_binary P B hB]
  simp only [defaultBehavior]
  ring

omit [Finite Y] in
/-- **No sample matches the default** (Section 5, the toxicity example). On a binary axis, if the
default behavior is strictly between `0` and `1`, no response scores exactly the default. -/
theorem no_response_scores_default (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (hμ : 0 < defaultBehavior P B 0) (hμ1 : defaultBehavior P B 0 < 1)
    (y : Y) : B.score y 0 ≠ defaultBehavior P B 0 := by
  rcases hB y with h | h <;> rw [h] <;> intro h' <;> linarith

/-- **Zero profile entropy does not make responses cluster at the default** (Section 5). A one-axis
characterization has profile entropy `0`, the extreme of the entropy symptom (Eq. 14). Its
expected deviance is `2 μ (1 − μ)`, which is positive when `μ` is strictly between `0` and `1`,
so the deviance symptom (Eq. 15) is absent. -/
theorem one_axis_entropy_zero_deviance_pos (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) (hμ : 0 < defaultBehavior P B 0) (hμ1 : defaultBehavior P B 0 < 1) :
    profileEntropy (defaultBehavior P B) = 0 ∧ 0 < expectedDeviance P B := by
  refine ⟨profileEntropy_single_axis _ hμ, ?_⟩
  rw [expectedDeviance_binary P B hB]
  have : 0 < 1 - defaultBehavior P B 0 := by linarith
  positivity

end LeanInterp.Homogenization
