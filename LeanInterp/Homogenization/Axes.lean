import LeanInterp.Homogenization.Profile

/-!
# Duplicated and negated axes (Section 5)

Section 5 warns that "an axis that is duplicated or negated changes the profile without changing a
single response". We prove it. Start from a one-axis characterization `B`. Add a second axis that
repeats the first (a **duplicate**) or scores `1 - B` (a **negation**). No response and no
probability changes, and the deviance of every response stays the same. The profile entropy
changes, from `0` to `log 2` for the duplicate and to the binary entropy of the default for the
negation. So the entropy reading is meaningful only for axes that partition a category and only
against a fixed characterization, as the paper says.

## Main declarations

* `twoAxes`: append one axis to a one-axis characterization.
* `duplicate_changes_profile_not_responses`: the duplicate case.
* `negate_changes_profile_not_responses`: the negation case.
-/

namespace LeanInterp.Homogenization

open Finset Real

variable {Y : Type*}

/-- Append a second axis `a` to a one-axis characterization. The responses are the same; only the
list of questions asked about them grows. -/
def twoAxes (B : BehaviorCharacterization Y 1) (a : Y → ℝ) (ha : ∀ y, a y ∈ Set.Icc (0 : ℝ) 1) :
    BehaviorCharacterization Y 2 where
  score y := ![B.score y 0, a y]
  score_mem y i := by
    fin_cases i
    · exact B.score_mem y 0
    · exact ha y

/-- The duplicate of the only axis of `B`. -/
def duplicateAxis (B : BehaviorCharacterization Y 1) : BehaviorCharacterization Y 2 :=
  twoAxes B (fun y => B.score y 0) (B.score_mem · 0)

/-- The negation `1 - B` of the only axis of `B`, added as a second axis. -/
def negateAxis (B : BehaviorCharacterization Y 1) : BehaviorCharacterization Y 2 :=
  twoAxes B (fun y => 1 - B.score y 0) fun y =>
    ⟨by linarith [(B.score_mem y 0).2], by linarith [(B.score_mem y 0).1]⟩

/-- The norm of a pair whose entries have equal squares is the absolute value of one entry. -/
theorem rms_pair {a b : ℝ} (h : b ^ 2 = a ^ 2) : rms ![a, b] = |a| := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [rms, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h]
  rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  simp [h2]

variable [Finite Y]

omit [Finite Y] in
/-- **A duplicated axis changes the profile, not the responses.** Let `B` have one axis with a
positive default `μ`. Duplicating the axis leaves the deviance of every response unchanged and
moves the profile entropy from `0` to `log 2`. -/
theorem duplicate_changes_profile_not_responses (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hμ : 0 < defaultBehavior P B 0) :
    profileEntropy (defaultBehavior P B) = 0 ∧
      profileEntropy (defaultBehavior P (duplicateAxis B)) = Real.log 2 ∧
      ∀ y, localDeviance P (duplicateAxis B) y = localDeviance P B y := by
  have hd : defaultBehavior P (duplicateAxis B) =
      ![defaultBehavior P B 0, defaultBehavior P B 0] := by
    funext i; fin_cases i <;> rfl
  refine ⟨profileEntropy_single_axis _ hμ, ?_, fun y => ?_⟩
  · have hp : profile ![defaultBehavior P B 0, defaultBehavior P B 0] = fun _ => 1 / 2 := by
      funext i; fin_cases i <;>
        simp [profile] <;> field_simp <;> ring
    rw [hd, profileEntropy, hp]
    simp [shannonEntropy, Real.negMulLog]
  · have ho : orientation (duplicateAxis B) (defaultBehavior P (duplicateAxis B)) y =
        ![B.score y 0 - defaultBehavior P B 0, B.score y 0 - defaultBehavior P B 0] := by
      funext i; fin_cases i <;> simp only [orientation, hd] <;> simp [duplicateAxis, twoAxes]
    rw [localDeviance, deviance, ho, rms_pair rfl, localDeviance, deviance_one_axis]

/-- **A negated axis changes the profile, not the responses.** Let `B` have one axis with default
`μ` strictly between `0` and `1`. Adding the axis `1 - B` leaves every deviance unchanged. The
profile entropy moves from `0` to the binary entropy of `μ`, which is positive. -/
theorem negate_changes_profile_not_responses (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hμ : 0 < defaultBehavior P B 0) (hμ1 : defaultBehavior P B 0 < 1) :
    profileEntropy (defaultBehavior P B) = 0 ∧
      profileEntropy (defaultBehavior P (negateAxis B)) =
        Real.binEntropy (defaultBehavior P B 0) ∧
      0 < Real.binEntropy (defaultBehavior P B 0) ∧
      ∀ y, localDeviance P (negateAxis B) y = localDeviance P B y := by
  have hd : defaultBehavior P (negateAxis B) =
      ![defaultBehavior P B 0, 1 - defaultBehavior P B 0] := by
    funext i
    fin_cases i
    · rfl
    · have h : (fun y => 1 - B.score y 0) = fun y => 1 + (-1) * B.score y 0 := by
        funext y; ring
      change expectation P (fun y => 1 - B.score y 0) = 1 - defaultBehavior P B 0
      rw [h, expectation_add', expectation_const, expectation_const_mul]
      simp [defaultBehavior]
      ring
  refine ⟨profileEntropy_single_axis _ hμ, ?_, Real.binEntropy_pos hμ hμ1, fun y => ?_⟩
  · have hp : profile ![defaultBehavior P B 0, 1 - defaultBehavior P B 0] =
        ![defaultBehavior P B 0, 1 - defaultBehavior P B 0] := by
      funext i; fin_cases i <;> simp [profile]
    rw [hd, profileEntropy, hp, shannonEntropy_two_eq_binEntropy]
  · have ho : orientation (negateAxis B) (defaultBehavior P (negateAxis B)) y =
        ![B.score y 0 - defaultBehavior P B 0, -(B.score y 0 - defaultBehavior P B 0)] := by
      funext i; fin_cases i <;> simp only [orientation, hd] <;> simp [negateAxis, twoAxes]
    rw [localDeviance, deviance, ho, rms_pair (by ring), localDeviance, deviance_one_axis]

end LeanInterp.Homogenization
